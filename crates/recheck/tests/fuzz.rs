//! Test 3: differential fuzzing of the rechecker against the kernel.
//!
//! Elaborated declarations of the real programs are mutated (deterministic seeds) and
//! each mutant is given to both checkers, in an environment holding exactly the
//! declarations before it. When the kernel accepts one, the rechecker has to accept what the kernel
//! writes for it, as in `vow check`, with the same statement. When the rechecker refuses the mutant itself then,
//! that has a class too:
//!
//! - `kernel-recomputes`: the mutation corrupted an
//!   annotation (a binder or arm multiplicity, a recorded scrutinee type) that the kernel,
//!   being an elaborator, recomputes and the rechecker, being a checker, verifies.
//! - `kernel-other-proof`: the mutation left a proof of the right equation, but for the proofs in its calls. The kernel writes
//!   `{ ghost let _ = proof; auto }` there (LANGUAGE.md 5.4), or a proof that it found instead of the `auto`.
//! - `kernel-fills-in`: the body needs something else that the kernel writes: a proof for an `auto` (8.3), laws in front of one, or a
//!   `let` for an argument that has to be computed before another one is moved.
//! - `ownership-only`: the kernel rejects only with ownership errors (E25xx, 7.2), which
//!   the rechecker does not re-check by design.
//! - `kernel-accepts-only`, `kernel-says-other` (the statement is another one) and `rechecker-accepts-only`: real
//!   disagreements, listed with samples for investigation.
//!
//! `cargo test` runs a short deterministic campaign; the long one (100,000 mutants) is
//! `#[ignore]`d: `cargo test -p vow-recheck --test fuzz -- --ignored --nocapture`.

mod common;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use common::damage::*;
use common::terms::*;
use common::*;
use vow_core::builtins::REFINED;
use vow_core::{Decl, FnDecl, FnKind, Mult, Name, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;

/// Whether two terms are equal except for what the kernel recomputes: binder and arm
/// multiplicities, the recorded scrutinee type, and `auto`, elaborated to `refl` or to
/// itself behind the facts of the laws it used, `let ghost _ : fact = law ..; auto` (8.1).
/// The rechecker solves without looking for laws, so it can miss the first `auto`; it must
/// accept the second one, which `campaign` asks it. The kernel also writes the steps between a
/// refinement type and what it refines: `x.self` for `x`, and `T.of(x, proof)`.
///
/// With `proofs` the proof `a` of an equation may be `{ ghost let _ = a; .. }`: with another proof behind it, which the kernel writes
/// where `a` proves the same only with other proofs in its calls. And any proof may stand for an `auto`. The rechecker has to accept
/// those, so they are not compared.
fn same(a: &TermRef, b: &TermRef, proofs: bool) -> bool {
    same_shape(a, b, proofs)
        || converted(b).is_some_and(|x| same(a, x, proofs))
        || (proofs && in_front(b).is_some_and(|x| same(a, x, proofs)))
}

/// The proof `t` of an equation in `{ ghost let _ = t; .. }`.
fn in_front(t: &TermRef) -> Option<&TermRef> {
    let Term::Let { mult: Mult::Ghost, name, ty: Some(ty), val, .. } = &**t else { return None };
    (&**name == "_" && matches!(**ty, Term::Eq { .. })).then_some(val)
}

/// The `x` in `x.self` and in `T.of(x, proof)`.
fn converted(t: &TermRef) -> Option<&TermRef> {
    match &**t {
        Term::Match { scrut, eq_name: None, arms, .. } => match arms.as_slice() {
            [arm] if &*arm.ctor == REFINED && arm.binders.len() == 2 => matches!(*arm.body, Term::Var { idx: 1, .. }).then_some(scrut),
            _ => None,
        },
        Term::App { fun, .. } => {
            let Term::App { fun: head, arg, .. } = &**fun else { return None };
            let mut head = head;
            while let Term::App { fun, .. } = &**head {
                head = fun;
            }
            matches!(&**head, Term::Global { name, .. } if name.strip_suffix(REFINED).is_some_and(|t| t.ends_with('.'))).then_some(arg)
        }
        _ => None,
    }
}

/// The function of a law in short and the parameters of its type, without the names of members behind them.
fn without_members(mut t: &TermRef) -> Option<&TermRef> {
    while let Term::App { fun, arg, .. } = &**t {
        t = fun;
        if matches!(**arg, Term::LeftOut { .. }) {
            return Some(t);
        }
    }
    None
}

fn same_shape(a: &TermRef, b: &TermRef, proofs: bool) -> bool {
    match (&**a, &**b) {
        // The kernel writes the members that a law rests on itself.
        (Term::Field { scrut: x, field: f, .. }, Term::Field { scrut: y, field: g, .. }) if f == g && f.contains('.') => {
            let (x, y) = (without_members(x), without_members(y));
            x.is_some() == y.is_some() && x.zip(y).is_none_or(|(x, y)| same(x, y, proofs))
        }
        (Term::Auto { .. }, Term::Refl { .. }) => true,
        (Term::Auto { .. }, _) if proofs => true,
        (Term::Auto { .. }, Term::Let { mult: Mult::Ghost, body, .. }) => same(a, body, proofs),
        (
            Term::Match { scrut: s1, eq_name: q1, motive: m1, arms: a1, .. },
            Term::Match { scrut: s2, eq_name: q2, motive: m2, arms: a2, .. },
        ) => {
            same(s1, s2, proofs)
                && q1.is_some() == q2.is_some()
                && match (m1, m2) {
                    (Some(x), Some(y)) => same(&x.body, &y.body, proofs),
                    (None, None) => true,
                    _ => false,
                }
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| x.ctor == y.ctor && x.binders.len() == y.binders.len() && same(&x.body, &y.body, proofs))
        }
        (Term::Pi { .. }, Term::Pi { .. }) | (Term::Lam { .. }, Term::Lam { .. }) | (Term::Let { .. }, Term::Let { .. }) => {
            let (ca, cb) = (children(a), children(b));
            ca.len() == cb.len() && ca.iter().zip(&cb).all(|(x, y)| same(x, y, proofs))
        }
        (Term::Loop { vars: v1, .. }, Term::Loop { vars: v2, .. }) => {
            let (ca, cb) = (children(a), children(b));
            v1.len() == v2.len() && ca.len() == cb.len() && ca.iter().zip(&cb).all(|(x, y)| same(x, y, proofs))
        }
        _ => {
            let (ca, cb) = (children(a), children(b));
            std::mem::discriminant(&**a) == std::mem::discriminant(&**b)
                && ca.len() == cb.len()
                && leaf_eq(a, b)
                && ca.iter().zip(&cb).all(|(x, y)| same(x, y, proofs))
        }
    }
}

fn leaf_eq(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Var { idx: x, .. }, Term::Var { idx: y, .. }) => x == y,
        (Term::Global { name: x, .. }, Term::Global { name: y, .. }) => x == y,
        (Term::Type { level: x, .. }, Term::Type { level: y, .. }) => x == y,
        (Term::Int { value: x, .. }, Term::Int { value: y, .. }) => x == y,
        (Term::Str { bytes: x, .. }, Term::Str { bytes: y, .. }) => x == y,
        (Term::Float { bits: x, .. }, Term::Float { bits: y, .. }) => x == y,
        _ => true,
    }
}

fn same_modulo_annotations(a: &Decl, b: &Decl) -> bool {
    same_decl(a, b, false)
}

fn same_decl(a: &Decl, b: &Decl, proofs: bool) -> bool {
    let mut ta = Vec::new();
    let mut tb = Vec::new();
    map_terms(a, &mut |t| {
        ta.push(t.clone());
        t.clone()
    });
    map_terms(b, &mut |t| {
        tb.push(t.clone());
        t.clone()
    });
    ta.len() == tb.len() && ta.iter().zip(&tb).all(|(x, y)| same(x, y, proofs))
}

#[derive(Default)]
struct Report {
    mutants: usize,
    both_accept: usize,
    both_reject: usize,
    /// class -> count
    classes: BTreeMap<String, usize>,
    samples: BTreeMap<String, Vec<String>>,
}

impl Report {
    fn note(&mut self, class: String, sample: String) {
        *self.classes.entry(class.clone()).or_default() += 1;
        let s = self.samples.entry(class).or_default();
        if s.len() < 3 {
            s.push(sample);
        }
    }
}

fn codes(r: &Result<(), Vec<vow_core::Diag>>) -> String {
    match r {
        Ok(()) => "ok".into(),
        Err(d) => {
            let mut c: Vec<&str> = d.iter().map(|d| d.code).collect();
            c.sort();
            c.dedup();
            c.join(",")
        }
    }
}

/// Whether `b`, which the kernel wrote for `a`, says the same: all of it but for proofs, and for a function its parameters and its result.
fn same_statement(a: &Decl, b: &Decl) -> bool {
    let said = |d: &Decl| {
        let mut d = d.clone();
        let done = |f: &mut FnDecl| (f.body, f.decreases) = (mk(Term::Auto { span: Span::NONE }), None);
        match &mut d {
            Decl::Fn(f) => done(f),
            Decl::Rec(r) => std::iter::once(&mut r.first).chain(&mut r.rest).for_each(done),
            _ => {}
        }
        d
    };
    same_decl(&said(a), &said(b), true)
}

/// The class of the mutant `m` that the kernel accepts as `elab`, where `mine` is what the rechecker says of `m` itself. `None` when both
/// accept it. The rechecker keeps `elab` under the name `name`.
fn accepted(m: &Decl, elab: &Decl, name: &str, mine: &Result<(), Vec<vow_core::Diag>>, rc: &mut Rechecker) -> Option<&'static str> {
    Some(if rc.add(&rename(elab, name)).is_err() {
        "kernel-accepts-only"
    } else if !same_statement(m, elab) {
        "kernel-says-other"
    } else if mine.is_ok() {
        return None;
    } else if same_modulo_annotations(m, elab) {
        "kernel-recomputes"
    } else if codes(mine) == "E2602" && same_decl(m, elab, true) {
        "kernel-other-proof"
    } else {
        "kernel-fills-in"
    })
}

/// Runs `n` mutants (spread over the corpus) with `seed`.
fn campaign(n: usize, seed: u64) -> Report {
    campaign_with(corpus().into_iter().filter(|p| p.file).collect(), OPS, n, seed)
}

/// Runs `n` mutants of `programs`, each made by one of `ops`.
fn campaign_with(programs: Vec<Program>, ops: &'static [&'static str], n: usize, seed: u64) -> Report {
    campaign_of(programs, ops, n, seed, Decl::clone)
}

/// The same with `last` of each mutant.
fn campaign_of(programs: Vec<Program>, ops: &'static [&'static str], n: usize, seed: u64, last: fn(&Decl) -> Decl) -> Report {
    let elaborated: Vec<(String, Vec<Decl>)> = vow_kernel::with_big_stack(|| {
        // Elaborating needs the kernel; the result is moved back as plain data.
        Carry(programs.iter().filter_map(elaborate).map(|e| (e.name, e.decls)).collect::<Vec<_>>())
    })
    .0;
    // The standard library is mutated once, in its own program; every other program
    // contributes only the declarations after it.
    let n_std = elaborated.iter().find(|e| e.0 == "std").map_or(0, |e| e.1.len());
    let targets = |name: &str, len: usize| if name == "std" { len } else { len.saturating_sub(n_std) };
    let total_decls: usize = elaborated.iter().map(|e| targets(&e.0, e.1.len())).sum();
    let per_decl = n.div_ceil(total_decls.max(1)).max(1);
    let job = Carry(elaborated);
    let report = vow_kernel::with_big_stack(move || {
        let job = job;
        let elaborated = job.0;
        let mut rep = Report::default();
        let mut rng = Rng(seed | 1);
        let mut id = 0usize;
        // Passes over the corpus until `n` mutants are made (the last pass stops early).
        'all: for (name, decls) in elaborated.iter().cycle().take(elaborated.len() * 4) {
            let p = pools(decls);
            let mut env = Env::new();
            let mut rc = Rechecker::new();
            let first = decls.len() - targets(name, decls.len());
            for (di, d) in decls.iter().enumerate() {
                let (mut made, mut tries) = (0, 0);
                while di >= first && made < per_decl && tries < per_decl * 4 {
                    tries += 1;
                    if rep.mutants >= n {
                        break 'all;
                    }
                    let op = ops[rng.below(ops.len())];
                    let Some(m) = mutate(&mut rng, d, &p, op) else { continue };
                    made += 1;
                    id += 1;
                    let m = rename(&last(&m), &format!("{}~m{id}", d.name()));
                    rep.mutants += 1;
                    let kernel = env.check_decl(&m);
                    let mine = rc.add(&m);
                    let sample = || format!("{name} / `{}` / {op}", d.name());
                    match (&kernel, &mine) {
                        (Ok(elab), _) => {
                            // One that the rechecker refuses is kept as the kernel wrote it by the same name, which the kernel may use in a
                            // later proof.
                            let as_written = if mine.is_ok() { format!("{}~e{id}", d.name()) } else { m.name().to_string() };
                            match accepted(&m, elab, &as_written, &mine, &mut rc) {
                                None => rep.both_accept += 1,
                                Some(class) => {
                                    rep.note(format!("{class} [{op}] rechecker:{}", codes(&mine)), format!("{} {:?}", sample(), mine));
                                }
                            }
                        }
                        (Err(_), Err(_)) => rep.both_reject += 1,
                        (Err(k), Ok(())) => {
                            let mut kc: Vec<&str> = k.iter().map(|d| d.code).collect();
                            kc.sort();
                            kc.dedup();
                            // Ownership (E25xx, LANGUAGE.md 7.2) is out of the rechecker's scope.
                            let class = if kc.iter().all(|c| c.starts_with("E25")) {
                                "ownership-only"
                            } else if k.iter().all(type_for_own) {
                                "type-for-own"
                            } else {
                                "rechecker-accepts-only"
                            };
                            rep.note(format!("{class} [{op}] kernel:{}", kc.join(",")), format!("{} {k:?}", sample()));
                        }
                    }
                }
                // The original goes in, so the next declaration sees its dependencies.
                let _ = env.check_decl(d);
                let _ = rc.add(d);
            }
        }
        Carry(rep)
    });
    report.0
}

/// Moves a value out of the kernel's big-stack thread (it blocks while that thread runs).
struct Carry<T>(T);
// SAFETY: `with_big_stack` runs the closure to completion on another thread while the
// caller blocks; the value is created there and only read after the join.
unsafe impl<T> Send for Carry<T> {}

fn print(rep: &Report) {
    eprintln!(
        "fuzz: {} mutants, {} both accept, {} both reject, {} disagreements",
        rep.mutants,
        rep.both_accept,
        rep.both_reject,
        rep.classes.values().sum::<usize>()
    );
    for (c, n) in &rep.classes {
        eprintln!("  {n:6}  {c}");
        for s in &rep.samples[c] {
            eprintln!("          e.g. {}", s.chars().take(400).collect::<String>());
        }
    }
}

/// Whether the kernel only misses that a type of sort `Type` is not one of sort `Own`. It takes the first for the second in
/// an argument alone, and the rechecker everywhere, on purpose: see `type_for_own` in its `check.rs` and LANGUAGE.md 7.1.
fn type_for_own(d: &vow_core::Diag) -> bool {
    d.code == "E2002" && d.notes.iter().map(|n| &**n).eq(["expected: Own", "actual: Type"])
}

/// Unexplained disagreements: everything except what the kernel writes for a mutant, and `Type` for `Own`.
fn unexplained(rep: &Report) -> Vec<String> {
    let known = ["kernel-recomputes", "kernel-other-proof", "kernel-fills-in", "ownership-only", "type-for-own"];
    rep.classes.keys().filter(|c| !known.iter().any(|k| c.starts_with(k))).cloned().collect()
}

/// The kernel may write another body and another proof, and no other parameter, result or field.
#[test]
fn a_statement_stays_the_same() {
    let number = |value: i64| mk(Term::Int { value, span: Span::NONE });
    let auto = || mk(Term::Auto { span: Span::NONE });
    let equal = |lhs: TermRef, rhs: TermRef| {
        let ty = mk(Term::Global { name: "i64".into(), span: Span::NONE });
        mk(Term::Eq { ty, lhs, rhs, span: Span::NONE })
    };
    let f = |param: TermRef, ret: TermRef, body: TermRef| {
        Decl::Fn(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            member: None,
            kind: FnKind::Total,
            name: "f".into(),
            params: vec![vow_core::Param { name: "x".into(), mult: Mult::Many, ty: param, span: Span::NONE }],
            ret,
            body,
            export: false,
            compile: false,
            constant: false,
            lends: None,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            span: Span::NONE,
        })
    };
    let said = f(equal(number(1), number(2)), equal(number(3), auto()), number(4));
    let with = |param: i64, ret: i64, body: i64| f(equal(number(1), number(param)), equal(number(ret), number(7)), number(body));
    assert!(same_statement(&said, &said) && same_statement(&said, &with(2, 3, 4)) && same_statement(&said, &with(2, 3, 5)));
    assert!(!same_statement(&said, &with(5, 3, 4)) && !same_statement(&said, &with(2, 5, 4)));
    assert!(!same_statement(&with(2, 3, 4), &said), "the kernel writes no `auto` for something else");
}

/// Another variable in a type can be a value of a refinement where a number was. The kernel takes
/// the number out of it, and the rechecker accepts what it wrote.
#[test]
fn a_refinement_where_a_number_was() {
    let programs: Vec<Program> = corpus().into_iter().filter(|p| p.name.ends_with("bank.vow")).collect();
    let written = vow_kernel::with_big_stack(move || {
        let e = elaborate(&programs[0]).expect("bank.vow is right");
        let (mut env, mut rc) = (Env::new(), Rechecker::new());
        let at = e.decls.iter().position(|d| &**d.name() == "Moved").expect("`Moved` of bank.vow");
        for d in &e.decls[..at] {
            env.check_decl(d).expect("the kernel accepts it");
            rc.add(d).expect("the rechecker accepts it");
        }
        let mut written = 0;
        for nth in 0.. {
            let mut seen = 0;
            let m = map_terms(&e.decls[at], &mut |t| {
                rewrite(t, &mut |x| {
                    let Term::Var { idx, span } = &**x else { return None };
                    seen += 1;
                    (seen == nth + 1).then(|| mk(Term::Var { idx: idx + 1, span: *span }))
                })
            });
            if seen <= nth {
                break;
            }
            let m = rename(&m, &format!("Moved~m{nth}"));
            if let (Ok(elab), Err(_)) = (env.check_decl(&m), rc.add(&m)) {
                assert!(same_modulo_annotations(&m, &elab), "{m:?}\n{elab:?}");
                rc.add(&rename(&elab, &format!("Moved~e{nth}"))).expect("the rechecker accepts what the kernel wrote");
                written += 1;
            }
        }
        written
    });
    assert!(written > 0, "no variable of `Moved` became a value of a refinement");
}

/// A type of sort `Type` where one of sort `Own` was asked for is the one thing that only the rechecker takes. The other way
/// round both refuse it.
#[test]
fn a_type_where_one_that_is_owned_was_asked_for() {
    let programs: Vec<Program> = corpus().into_iter().filter(|p| p.name == "std").collect();
    vow_kernel::with_big_stack(move || {
        let (mut env, mut rc) = (Env::new(), Rechecker::new());
        for d in &elaborate(&programs[0]).expect("std is right").decls {
            env.check_decl(d).expect("the kernel accepts it");
            rc.add(d).expect("the rechecker accepts it");
        }
        let mut both = |name: &str, ret: Term, body: &str| {
            let d = Decl::Fn(FnDecl {
                assumes: Vec::new(),
                limits: Vec::new(),
                member: None,
                kind: FnKind::Total,
                name: name.into(),
                params: vec![],
                ret: mk(ret),
                body: mk(Term::Global { name: body.into(), span: Span::NONE }),
                export: false,
                compile: false,
                constant: false,
                lends: None,
                decreases: None,
                ends: vow_core::Ends::Unsaid,
                span: Span::NONE,
            });
            (env.check_decl(&d).expect_err("the kernel refuses it"), rc.add(&d).is_ok())
        };
        let (kernel, mine) = both("F", Term::Own { span: Span::NONE }, "i64");
        assert!(kernel.iter().all(type_for_own) && mine, "{kernel:?}");
        let (kernel, mine) = both("G", Term::Type { level: 0, span: Span::NONE }, "Str");
        assert!(!kernel.iter().any(type_for_own) && !mine, "{kernel:?}");
    });
}

/// An `auto` for each part of the laws of arrays in turn. In the statement of `Array.get_new` it stands for the proof `lo`, so the value there
/// is another one than in the law that proves it, and the kernel needs a proof of its own that they are equal.
#[test]
fn auto_for_each_part_of_the_laws_of_arrays() {
    const LAWS: [&str; 3] = ["Array.get_new", "Array.get_set_same", "Array.get_set_other"];
    let programs: Vec<Program> = corpus().into_iter().filter(|p| p.name == "std").collect();
    vow_kernel::with_big_stack(move || {
        let (mut env, mut rc) = (Env::new(), Rechecker::new());
        let (mut laws, mut other_proofs) = (0, 0);
        for d in &elaborate(&programs[0]).expect("std is right").decls {
            if LAWS.contains(&&**d.name()) {
                laws += 1;
                for nth in 0.. {
                    let mut seen = 0;
                    let m = map_terms(d, &mut |t| {
                        rewrite(t, &mut |x| {
                            if !matches!(&**x, Term::App { .. } | Term::Var { .. }) {
                                return None;
                            }
                            seen += 1;
                            (seen == nth + 1).then(|| mk(Term::Auto { span: Span::NONE }))
                        })
                    });
                    if seen <= nth {
                        break;
                    }
                    let m = rename(&m, &format!("{}~m{nth}", d.name()));
                    let (kernel, mine) = (env.check_decl(&m), rc.add(&m));
                    match kernel {
                        Ok(elab) if mine.is_err() => {
                            let class = accepted(&m, &elab, m.name(), &mine, &mut rc).expect("the rechecker refuses it");
                            assert!(
                                ["kernel-recomputes", "kernel-other-proof", "kernel-fills-in"].contains(&class),
                                "part {nth} of `{}`: {class} {mine:?}",
                                d.name()
                            );
                            other_proofs += usize::from(class == "kernel-other-proof");
                        }
                        Ok(_) => {}
                        Err(k) => assert!(mine.is_err(), "part {nth} of `{}`, only the rechecker takes it: {k:?}", d.name()),
                    }
                }
            }
            env.check_decl(d).expect("the kernel accepts it");
            rc.add(d).expect("the rechecker accepts it");
        }
        assert_eq!(laws, LAWS.len());
        assert!(other_proofs > 0, "no `auto` made the kernel write another proof");
    });
}

#[test]
fn fuzz_short() {
    let rep = campaign(3_000, 0x5EED_0001);
    print(&rep);
    assert!(rep.mutants >= 2_900, "too few mutants: {}", rep.mutants);
    let bad = unexplained(&rep);
    assert!(bad.is_empty(), "unexplained disagreements: {bad:#?}");
}

/// Interfaces are a small part of the corpus: random changes to what was checked for them alone.
#[test]
fn fuzz_interfaces() {
    const OPS_HERE: &[&str] =
        &["replace-subterm", "swap-args", "change-global", "other-member", "other-member", "other-law", "change-mult"];
    // The name is a path, with `\` on Windows.
    let programs: Vec<_> = corpus().into_iter().filter(|p| p.name == "std" || p.name.ends_with("interfaces.vow")).collect();
    assert_eq!(programs.len(), 2, "the library and the program with interfaces");
    let rep = campaign_with(programs, OPS_HERE, 4_000, 0x5EED_0002);
    print(&rep);
    let bad = unexplained(&rep);
    assert!(bad.is_empty(), "unexplained disagreements: {bad:#?}");
}

/// `d` with one node for all applications, names, numbers and variables that are the same, in whatever scope they stand.
fn all_shared(d: &Decl) -> Decl {
    #[derive(PartialEq, Eq, Hash)]
    enum Node {
        Var(u32),
        Global(Name),
        Int(i64),
        App(*const Term, *const Term),
    }
    fn share(t: &TermRef, known: &mut HashMap<Node, TermRef>) -> TermRef {
        let parts: Vec<TermRef> = children(t).iter().map(|c| share(c, known)).collect();
        let node = match (&**t, &parts[..]) {
            (Term::Var { idx, .. }, _) => Node::Var(*idx),
            (Term::Global { name, .. }, _) => Node::Global(name.clone()),
            (Term::Int { value, .. }, _) => Node::Int(*value),
            (Term::App { .. }, [f, a]) => Node::App(Rc::as_ptr(f), Rc::as_ptr(a)),
            _ => return with_children(t, parts),
        };
        known.entry(node).or_insert_with(|| with_children(t, parts)).clone()
    }
    let mut known = HashMap::new();
    map_terms(d, &mut |t| share(t, &mut known))
}

/// Both checkers keep what a term is by its address. Here every equal part of a mutant is one term, also in different scopes: what holds
/// for it in one place must not be taken for true in another.
#[test]
fn fuzz_shared_types() {
    const TEXT: &str = "
        type P(A: Type, B: Type) { p(a: A, b: B) }
        type Q(A: Type, n: i64) { q(a: A) }
        type E0 { a(x: i64), b } derive (eq)
        type E1 { a(x: E0, y: E0), b } derive (eq)
        type E2 { a(x: E1, y: E1), b } derive (eq)
        fn one(ghost A: Type, ghost B: Type, a: A, b: B) -> P(P(P(A, B), P(A, B)), P(P(A, B), P(A, B))) {
          let x = P.p(a, b); let y = P.p(x, x); P.p(y, y)
        }
        fn other(ghost B: Type, ghost A: Type, b: B, a: A) -> P(P(P(A, B), P(A, B)), P(P(A, B), P(A, B))) {
          let x = P.p(a, b); let y = P.p(x, x); P.p(y, y)
        }
        fn first(ghost A: Type, x: P(P(A, A), P(A, A))) -> A { match x { p(y, _) => match y { p(a, _) => a } } }
        fn numbers(ghost n: i64, ghost m: i64, x: Q(P(Q(i64, n), Q(i64, m)), n), y: Q(P(Q(i64, n), Q(i64, m)), n)) -> P(Q(P(Q(i64, n), Q(i64, m)), n), Q(P(Q(i64, n), Q(i64, m)), n)) {
          P.p(x, y)
        }
        fn under(ghost A: Type, ghost B: Type, f: (x: P(A, B)) -> P(B, A), x: P(A, B)) -> P(P(A, B), P(B, A)) { P.p(x, f(x)) }
        fn same(a: E1, b: E1, c: E1, h: E2.eq(E2.a(a, b), E2.a(c, b))) -> E1.eq(a, c) { auto }
        fn twice(a: E1, b: E1) -> Eq(Bool, E2.eq(E2.a(a, a), E2.a(b, b)), E1.eq(a, b) && E1.eq(a, b)) { auto }
        fn count(x: i64) -> i64 { let y = x +% 1; let z = y +% y; z +% z }
        fn counted(x: i64) -> Eq(i64, count(x), 4 *% x +% 4) { auto }
        ";
    let program = || Program { name: "shared".into(), sources: vec![TEXT.into()], file: false };
    let whole = vow_kernel::with_big_stack(move || {
        elaborate(&program()).map(|e| (e.kernel_rejected, e.decls.last().map(|d| d.name().to_string())))
    });
    assert_eq!(whole, Some((0, Some("counted".to_string()))), "the program is right");
    const OPS_HERE: &[&str] = &["replace-subterm", "swap-args", "change-global", "change-var", "change-var", "change-int", "alter-motive"];
    // Each declaration gets as many mutants as any other, so the program is there several times.
    let mut programs = vec![Program { name: "std".into(), sources: vec![], file: false }];
    programs.extend((0..10).map(|_| program()));
    let rep = campaign_of(programs, OPS_HERE, 6_000, 0x5EED_0003, all_shared);
    print(&rep);
    assert!(rep.both_accept > 100 && rep.both_reject > 1_000);
    let bad = unexplained(&rep);
    assert!(bad.is_empty(), "unexplained disagreements: {bad:#?}");
}

#[test]
#[ignore = "long: 100,000 mutants; run with --ignored and read the report"]
fn fuzz_long() {
    let mut total = Report::default();
    for (i, seed) in [0xA11CE_u64, 0xB0B, 0xC0FFEE, 0xD00D].into_iter().enumerate() {
        let rep = campaign(25_000, seed);
        eprintln!("--- seed {i}");
        print(&rep);
        total.mutants += rep.mutants;
        total.both_accept += rep.both_accept;
        total.both_reject += rep.both_reject;
        for (c, n) in rep.classes {
            *total.classes.entry(c.clone()).or_default() += n;
            let s = total.samples.entry(c.clone()).or_default();
            for x in rep.samples[&c].iter() {
                if s.len() < 3 {
                    s.push(x.clone());
                }
            }
        }
    }
    eprintln!("=== total");
    print(&total);
    let bad = unexplained(&total);
    assert!(bad.is_empty(), "unexplained disagreements: {bad:#?}");
}
