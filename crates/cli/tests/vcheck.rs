//! The third checker, `apps/vcheck`, beside the second: on the programs of `examples/`, on parts of the library, and on
//! declarations that were damaged at random. Where the third says that a declaration is proved, the second accepts it.
//!
//! The long run: `cargo test --release -p vow-cli --test vcheck -- --ignored --nocapture`.

mod common;
#[path = "vcheck/disguise.rs"]
mod disguise;
#[path = "vcheck/owned.rs"]
mod owned;
#[path = "vcheck/procs.rs"]
mod procs;
#[path = "../../recheck/tests/common/mod.rs"]
mod real;
#[path = "vcheck/rounds.rs"]
mod rounds;
#[path = "vcheck/shares.rs"]
mod shares;
#[path = "vcheck/texts.rs"]
mod texts;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;
use std::sync::OnceLock;
use std::time::Duration;

use common::{run_cmd, s, vow, Out, TempDir};
use real::damage::{mutate, pools, rename, Rng, OPS};
use real::terms::*;
use vow_core::written::{Reason, Reasons};
use vow_core::{Arm, AxiomDecl, CtorDecl, DataDecl, Decl, Ends, FnDecl, FnKind, Motive, Mult, Param, Sort, Span, Term, TermRef};
use vow_recheck::Rechecker;

fn repo(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(path)
}

/// The third checker as a program.
fn checker() -> &'static Path {
    static EXE: OnceLock<(TempDir, PathBuf)> = OnceLock::new();
    let (_, exe) = EXE.get_or_init(|| {
        let dir = TempDir::new("vcheck");
        let exe = dir.path("vcheck.exe");
        let r = vow(&["build", s(&repo("apps/vcheck/run.vow")), "-o", s(&exe)]);
        assert_eq!(r.status, Some(0), "{}", r.stderr);
        assert!(r.stdout.contains("axioms used: none"), "the proofs of vcheck use an axiom: {}", r.stdout);
        (dir, exe)
    });
    exe
}

fn check_file(file: &Path) -> Out {
    let r = run_cmd(Command::new(checker()).arg(file), Duration::from_secs(60));
    assert!(!r.timed_out, "vcheck did not end on {}", file.display());
    r
}

/// What the checker says of each name, in order: `proved`, `believed`, `not judged`, `out` or `refused`, and why.
fn verdicts(out: &str) -> Vec<(String, String, String)> {
    let kinds = ["proved", "believed", "not judged", "out", "refused"];
    let one = |l: &str| {
        let kind = kinds.iter().find(|k| l.strip_prefix(**k).is_some_and(|r| r.starts_with(' ')))?;
        let rest = &l[kind.len() + 1..];
        let (name, why) = rest.split_once(": ").unwrap_or((rest, ""));
        Some(((*kind).to_string(), name.to_string(), why.to_string()))
    };
    out.lines().filter_map(one).collect()
}

/// Why each `auto` holds in those of `decls` that the second checker accepts.
fn reasons(decls: &[Decl]) -> Reasons {
    let mut second = Rechecker::new();
    second.note_reasons();
    for d in decls {
        let _ = second.add(d);
    }
    second.reasons()
}

fn judge(tag: &str, decls: &[Decl]) -> Vec<(String, String, String)> {
    let dir = TempDir::new(tag);
    let file = dir.path("text.core");
    let (bytes, left_out) = vow_core::written::write(decls, &reasons(decls));
    assert!(left_out.is_empty(), "{left_out:?}");
    std::fs::write(&file, bytes).expect("write");
    let r = check_file(&file);
    assert!(matches!(r.status, Some(0 | 1)), "{tag}: {:?} {}", r.status, r.stderr);
    verdicts(&r.stdout)
}

/// No file of these is refused, and the program ends with 0.
fn all_stand(files: Vec<PathBuf>) {
    let dir = TempDir::new("stand");
    let jobs = std::sync::Mutex::new(files.into_iter().enumerate());
    let proved = std::sync::atomic::AtomicUsize::new(0);
    checker();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some((i, file)) = jobs.lock().expect("jobs").next() else { return };
                let core = dir.path(&format!("{i}.core"));
                let w = vow(&["core", s(&file), "-o", s(&core)]);
                assert_eq!(w.status, Some(0), "{}: {}", file.display(), w.stderr);
                let r = check_file(&core);
                let bad: Vec<&str> = r.stdout.lines().filter(|l| l.starts_with("refused")).collect();
                assert!(bad.is_empty() && r.status == Some(0), "{}: {:?} {bad:?} {}", file.display(), r.status, r.stderr);
                proved.fetch_add(r.stdout.lines().filter(|l| l.starts_with("proved ")).count(), std::sync::atomic::Ordering::SeqCst);
            });
        }
    });
    let n = proved.load(std::sync::atomic::Ordering::SeqCst);
    println!("{n} proved");
    assert!(n > 500, "only {n} declarations were proved");
}

#[test]
fn examples_stand() {
    all_stand(common::vow_files(&repo("examples")));
}

#[test]
fn parts_of_the_library_stand() {
    all_stand(
        ["list", "sort", "map", "ordmap", "bigint", "deque", "laws/sort", "laws/deque"].map(|n| repo(&format!("std/{n}.vow"))).into(),
    );
}

/// Damages the declarations that the third checker proves, `n` for each program, and compares.
fn damaged(programs: &[&str], n: usize, seed: u64) {
    let sources = |p: &&str| real::Program { name: (*p).into(), sources: vec![real::read(&repo(p))], file: true };
    let programs: Vec<real::Program> = programs.iter().map(sources).collect();
    checker();
    let (mut both, mut neither, mut unsure) = (0, 0, 0);
    let mut only_second: BTreeMap<String, usize> = BTreeMap::new();
    let mut only_third = Vec::new();
    for p in programs {
        // Neither a declaration nor what the second checker says of it can move to another thread.
        let r = std::thread::scope(|scope| {
            let run = || one_program(&p, n, seed);
            std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(scope, run).expect("thread").join().expect("no panic")
        });
        both += r.both;
        neither += r.neither;
        unsure += r.unsure;
        only_third.extend(r.only_third);
        r.only_second.into_iter().for_each(|k| *only_second.entry(k).or_default() += 1);
    }
    println!("both accept {both}, both refuse {neither}, not judged {unsure}");
    only_second.iter().for_each(|(k, n)| println!("  only the second accepts: {n:5} {k}"));
    assert!(only_third.is_empty(), "the third checker accepts what the second refuses:\n{}", only_third.join("\n"));
    assert!(neither > n / 4 && both > 0, "the damage does not reach the fragment");
}

#[derive(Default)]
struct Compared {
    both: usize,
    neither: usize,
    unsure: usize,
    only_second: Vec<String>,
    only_third: Vec<String>,
}

/// A `proc` as a `fn` with the same body, and the other way round, without what a `proc` says of its end.
fn of_other_kind(d: &Decl) -> Option<Decl> {
    let Decl::Fn(f) = d else { return None };
    let kind = if f.kind == FnKind::Proc { FnKind::Total } else { FnKind::Proc };
    Some(Decl::Fn(FnDecl { kind, ends: Ends::Unsaid, ..f.clone() }))
}

fn one_program(p: &real::Program, n: usize, seed: u64) -> Compared {
    let e = real::elaborate(p).unwrap_or_else(|| panic!("{} does not parse", p.name));
    assert_eq!(e.kernel_rejected, 0, "{}", p.name);
    let first = judge("whole", &e.decls);
    let refused: Vec<_> = first.iter().filter(|v| v.0 == "refused").collect();
    assert!(refused.is_empty(), "{}: {refused:?}", p.name);
    let proved: HashSet<String> = first.into_iter().filter(|v| v.0 == "proved").map(|v| v.1).collect();
    let pools = pools(&e.decls);
    let targets: Vec<usize> = (0..e.decls.len()).filter(|i| proved.contains(&**e.decls[*i].name())).collect();
    let mut rng = Rng(seed | 1);
    let mut wanted = vec![0; e.decls.len()];
    (0..n).for_each(|_| wanted[targets[rng.below(targets.len())]] += 1);
    let (mut second, mut all, mut made) = (Rechecker::new(), Vec::new(), Vec::new());
    for (i, d) in e.decls.iter().enumerate() {
        for _ in 0..wanted[i] {
            let op = if rng.below(12) == 0 { "change-kind" } else { OPS[rng.below(OPS.len())] };
            let changed = if op == "change-kind" { of_other_kind(d) } else { mutate(&mut rng, d, &pools, op) };
            let Some(m) = changed else { continue };
            let name = format!("{}~m{}", d.name(), made.len());
            let mut m = rename(&m, &name);
            // And then, in every third, one of its types says the same in another way.
            let (mut op, types) = (op.to_string(), disguise::types_in(&m));
            if types > 0 && rng.below(3) == 0 {
                let way = disguise::WAYS[rng.below(disguise::WAYS.len())];
                let hidden = disguise::disguised(&m, rng.below(types), way, &format!("{name}~type"), &mut |d| second.add(d).is_ok());
                if let Some((types, hides)) = hidden {
                    all.extend(types);
                    m = hides;
                    op = format!("{op}, {way}");
                }
            }
            if let Decl::Fn(f) = &mut m {
                // Its reasons are its own.
                f.body = fresh(&f.body);
            }
            let verdict = second.add(&m).map_err(|e| e.iter().map(|d| d.code).collect::<Vec<_>>().join(","));
            made.push((m.name().clone(), op, verdict, format!("{m:?}")));
            all.push(m);
        }
        let _ = second.add(d);
        all.push(d.clone());
    }
    let third = judge("damaged", &all);
    let mut r = Compared::default();
    for (name, op, verdict, text) in made {
        // A data type is right if each of its constructors is.
        let mine: Vec<_> = third.iter().filter(|v| v.1 == *name || v.1.strip_prefix(&*name).is_some_and(|c| c.starts_with('.'))).collect();
        assert!(!mine.is_empty(), "nothing is said of {name}");
        let yes = mine.iter().all(|v| v.0 == "proved");
        let no = mine.iter().any(|v| v.0 == "refused");
        match (yes, no, verdict) {
            (true, _, Ok(())) => r.both += 1,
            (true, _, Err(e)) => r.only_third.push(format!("{} `{name}` [{op}] {e}: {}", p.name, &text[..text.len().min(1500)])),
            (_, true, Err(_)) => r.neither += 1,
            (_, true, Ok(())) => {
                let why = &mine.iter().find(|v| v.0 == "refused").expect("one is refused").2;
                r.only_second.push(format!("[{op}] {} `{name}`: {why}: {}", p.name, &text[..text.len().min(1500)]));
            }
            _ => r.unsure += 1,
        }
    }
    r
}

/// Programs without imports whose proofs are mostly inside the fragment.
const PROGRAMS: [&str; 6] = [
    "crates/cli/tests/vcheck/core.vow",
    "crates/cli/tests/vcheck/owned.vow",
    "crates/cli/tests/vcheck/procs.vow",
    "examples/nat.vow",
    "examples/light.vow",
    "examples/generic.vow",
];

#[test]
fn damaged_declarations() {
    damaged(&PROGRAMS, 600, 0x7E57);
}

#[test]
#[ignore = "minutes"]
fn damaged_declarations_long() {
    for seed in 1..=20 {
        damaged(&PROGRAMS, 5000, seed * 0x9E37_79B9);
    }
}

// ----- Attacks -----

fn ty(level: u32) -> TermRef {
    mk(Term::Type { level, span: Span::NONE })
}

fn eq(t: TermRef, a: TermRef, b: TermRef) -> TermRef {
    mk(Term::Eq { ty: t, lhs: a, rhs: b, span: Span::NONE })
}

fn refl(t: TermRef, a: TermRef) -> TermRef {
    mk(Term::Refl { ty: t, val: a, span: Span::NONE })
}

fn pi(mult: Mult, dom: TermRef, cod: TermRef) -> TermRef {
    mk(Term::Pi { mult, name: "x".into(), dom, cod, span: Span::NONE })
}

fn lam(mult: Mult, dom: TermRef, body: TermRef) -> TermRef {
    mk(Term::Lam { mult, name: "x".into(), dom, body, span: Span::NONE })
}

fn param(mult: Mult, ty: TermRef) -> Param {
    Param { mult, name: "x".into(), ty, span: Span::NONE }
}

fn data(name: &str, params: Vec<Param>, sort: Sort, ctors: Vec<(&str, Vec<Param>)>) -> Decl {
    let ctors = ctors.into_iter().map(|(n, fields)| CtorDecl { name: n.into(), fields, span: Span::NONE }).collect();
    Decl::Data(DataDecl { name: name.into(), params, sort, ctors, ends: Vec::new(), span: Span::NONE })
}

fn function(name: &str, params: Vec<Param>, ret: TermRef, body: TermRef) -> Decl {
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        member: None,
        kind: FnKind::Total,
        name: name.into(),
        params,
        ret,
        body,
        export: false,
        compile: false,
        constant: false,
        lends: None,
        decreases: None,
        ends: Ends::Unsaid,
        span: Span::NONE,
    })
}

/// `match scrut returns motive { arms }`, each arm with its number of fields.
fn case(scrut: TermRef, scrut_ty: TermRef, eq_name: Option<&str>, motive: TermRef, arms: &[(&str, usize, TermRef)]) -> TermRef {
    let arm = |(c, n, body): &(&str, usize, TermRef)| Arm {
        ctor: (*c).into(),
        binders: vec!["y".into(); *n],
        mults: vec![Mult::Many; *n],
        body: body.clone(),
        span: Span::NONE,
    };
    mk(Term::Match {
        scrut,
        scrut_ty: Some(scrut_ty),
        eq_name: eq_name.map(Into::into),
        motive: Some(Motive { name: "z".into(), body: motive }),
        arms: arms.iter().map(arm).collect(),
        borrow: false,
        span: Span::NONE,
    })
}

/// `let x: N = N.z; body`.
fn let_n(mult: Mult, val: TermRef, body: TermRef) -> TermRef {
    let run = vow_core::Run::Here;
    mk(Term::Let { mult, name: "x".into(), ty: Some(gl("N")), val, body, run, span: Span::NONE })
}

/// Ways to say something false, or to compute without an end. Each has a name that begins with `bad`, and neither checker takes it.
fn attacks() -> Vec<Decl> {
    let (many, ghost) = (Mult::Many, Mult::Ghost);
    let (n, no, i64t, boolt) = (|| gl("N"), || gl("No"), || gl("i64"), || gl("Bool"));
    let s = |x: TermRef| app(gl("N.s"), &[x]);
    let one = |t: TermRef| vec![param(many, t)];
    vec![
        data("N", vec![], Sort::Type(0), vec![("z", vec![]), ("s", one(n()))]),
        data("No", vec![], Sort::Type(0), vec![]),
        // A type that is built from functions on itself has a value without an end.
        data("bad_negative", vec![], Sort::Type(0), vec![("mk", one(pi(many, gl("bad_negative"), no())))]),
        data("bad_behind", vec![], Sort::Type(0), vec![("mk", one(pi(many, pi(many, gl("bad_behind"), no()), no())))]),
        data(
            "bad_other_parameter",
            vec![param(ghost, ty(0))],
            Sort::Type(0),
            vec![("mk", one(app(gl("bad_other_parameter"), &[eq(ty(0), var(0), var(0))])))],
        ),
        // A type that holds all types is as large as they are.
        data("bad_small", vec![], Sort::Type(0), vec![("mk", one(ty(0)))]),
        data("bad_forward", vec![], Sort::Type(0), vec![("mk", one(gl("bad_later")))]),
        data("bad_type", vec![], Sort::Type(0), vec![("mk", one(int(3)))]),
        function("bad_universe", vec![], ty(0), ty(0)),
        function("bad_itself", vec![], no(), gl("bad_itself")),
        function("bad_round", vec![param(many, n())], no(), app(gl("bad_round"), &[var(0)])),
        function("bad_up", vec![param(many, n())], no(), app(gl("bad_up"), &[s(var(0))])),
        function("bad_later", vec![], no(), gl("bad_nowhere")),
        function("bad_in_its_type", vec![], eq(n(), gl("bad_in_its_type"), gl("N.z")), refl(n(), gl("N.z"))),
        // Calls itself with a part of the wrong parameter, and with parts of a value that is no part.
        function(
            "bad_exchange",
            vec![param(many, n()), param(many, n())],
            no(),
            case(
                var(0),
                n(),
                None,
                no(),
                &[("z", 0, app(gl("bad_exchange"), &[var(0), var(1)])), ("s", 1, app(gl("bad_exchange"), &[var(2), var(0)]))],
            ),
        ),
        function(
            "bad_other_part",
            vec![param(many, n())],
            no(),
            case(
                s(var(0)),
                n(),
                None,
                no(),
                &[("z", 0, app(gl("bad_other_part"), &[var(0)])), ("s", 1, app(gl("bad_other_part"), &[var(0)]))],
            ),
        ),
        function(
            "bad_as_value",
            vec![param(many, n())],
            no(),
            app(lam(many, pi(many, n(), no()), app(var(0), &[var(1)])), &[gl("bad_as_value")]),
        ),
        // Arms: one is missing, they are exchanged, there is one too many, one is of another type.
        function("bad_few", vec![param(many, n())], n(), case(var(0), n(), None, n(), &[("s", 1, var(0))])),
        function(
            "bad_twice",
            vec![param(many, n())],
            n(),
            case(var(0), n(), None, n(), &[("z", 0, var(0)), ("s", 1, var(0)), ("s", 1, var(0))]),
        ),
        function(
            "bad_arm_of_other",
            vec![param(many, n())],
            n(),
            case(var(0), boolt(), None, n(), &[("true", 0, var(0)), ("false", 0, var(0))]),
        ),
        function("bad_fields", vec![param(many, n())], n(), case(var(0), n(), None, n(), &[("z", 1, var(0)), ("s", 1, var(0))])),
        function("bad_empty", vec![param(many, n())], no(), case(var(0), n(), None, no(), &[])),
        // The motive speaks of the value, and the arms are about others.
        function(
            "bad_motive",
            vec![param(many, n())],
            eq(n(), var(0), gl("N.z")),
            case(var(0), n(), None, eq(n(), var(0), gl("N.z")), &[("z", 0, refl(n(), gl("N.z"))), ("s", 1, refl(n(), gl("N.z")))]),
        ),
        // The equation of `with h` is the innermost variable, and says that the value is the constructor.
        function(
            "bad_equation",
            vec![param(many, n())],
            eq(n(), var(0), gl("N.z")),
            case(var(0), n(), Some("h"), eq(n(), var(1), gl("N.z")), &[("z", 0, var(0)), ("s", 1, var(0))]),
        ),
        function(
            "bad_field_for_equation",
            vec![param(many, n())],
            n(),
            case(var(0), n(), Some("h"), n(), &[("z", 0, gl("N.z")), ("s", 1, var(0))]),
        ),
        // Equations.
        function("bad_numbers", vec![], eq(i64t(), int(0), int(1)), refl(i64t(), int(0))),
        function("bad_sum", vec![], eq(i64t(), app(gl("i64.add"), &[int(i64::MAX), int(1)]), int(0)), refl(i64t(), int(0))),
        function(
            "bad_quotient",
            vec![param(ghost, no())],
            eq(i64t(), app(gl("i64.shl"), &[int(1), int(64)]), int(0)),
            refl(i64t(), int(0)),
        ),
        function("bad_truth", vec![], eq(boolt(), app(gl("i64.lt"), &[int(1), int(1)]), gl("Bool.true")), refl(boolt(), gl("Bool.true"))),
        function("bad_refl", vec![], eq(i64t(), int(7), int(7)), refl(n(), int(7))),
        function(
            "bad_elim",
            vec![param(ghost, eq(n(), gl("N.z"), s(gl("N.z"))))],
            no(),
            mk(Term::EqElim {
                ty: n(),
                lhs: gl("N.z"),
                rhs: gl("N.z"),
                motive: lam(ghost, n(), lam(ghost, eq(n(), gl("N.z"), var(0)), no())),
                proof: var(0),
                base: gl("Unit.unit"),
                span: Span::NONE,
            }),
        ),
        // Ways to use what is not there when a program runs.
        function("bad_ghost", vec![param(ghost, n())], n(), var(0)),
        function(
            "bad_ghost_match",
            vec![param(ghost, n())],
            i64t(),
            case(var(0), n(), None, i64t(), &[("z", 0, int(0)), ("s", 1, int(1))]),
        ),
        function("bad_ghost_argument", vec![param(ghost, n())], n(), app(lam(many, n(), var(0)), &[var(0)])),
        // `ref` where nothing is lent.
        data("bad_lent_parameter", vec![param(Mult::Ref, n())], Sort::Type(0), vec![]),
        data("bad_lent_field", vec![], Sort::Type(0), vec![("mk", vec![param(Mult::Ref, n())])]),
        data(
            "bad_owned_field",
            vec![param(ghost, mk(Term::Own { span: Span::NONE }))],
            Sort::Type(0),
            vec![("mk", vec![param(Mult::Linear, var(0))])],
        ),
        function("bad_lent_let", vec![], n(), let_n(ghost, let_n(Mult::Ref, gl("N.z"), var(0)), gl("N.z"))),
        // Variables and calls.
        function("bad_variable", vec![param(many, n())], n(), var(1)),
        function("bad_far_variable", vec![param(many, n())], n(), var(u32::MAX)),
        function("bad_call", vec![], n(), app(gl("N.z"), &[gl("N.z")])),
        function("bad_argument", vec![], n(), s(int(1))),
        function("bad_half", vec![], n(), gl("N.s")),
        // A name twice, also one of the first.
        data("Bool", vec![], Sort::Type(0), vec![("true", vec![])]),
        function("i64.add", vec![param(many, i64t()), param(many, i64t())], i64t(), int(0)),
        function("N", vec![], ty(0), no()),
    ]
}

#[test]
fn attacks_fail() {
    let all = attacks();
    let mut second = Rechecker::new();
    let mut refused = Vec::new();
    for (i, d) in all.iter().enumerate() {
        let r = second.add(d);
        assert_eq!(r.is_ok(), i < 2, "the second checker on `{}`: {r:?}", d.name());
        if r.is_err() {
            refused.push(d.name().to_string());
        }
    }
    let said = judge("attacks", &all);
    let of =
        |name: &str| said.iter().filter(|v| v.1 == name || v.1.strip_prefix(name).is_some_and(|c| c.starts_with('.'))).collect::<Vec<_>>();
    assert!(of("N").iter().take(3).all(|v| v.0 == "proved"), "{:?}", of("N"));
    for name in refused.iter().filter(|n| n.starts_with("bad")) {
        let v = of(name);
        assert!(!v.is_empty() && v.iter().any(|v| v.0 != "proved"), "the third checker takes `{name}`: {v:?}");
        // What is refused here has no way out as something that is only not judged, apart from a type inside of another.
        assert!(v.iter().any(|v| v.0 == "refused" || v.2 == "a type inside another type" || v.2.starts_with("uses ")), "{name}: {v:?}");
    }
    let twice: Vec<_> = said.iter().filter(|v| v.2 == "declared twice").collect();
    assert_eq!(twice.len(), 4, "{twice:?}");
}

/// `n` sums of a variable with itself, one in the other: a term of 2^n nodes in a text of a few thousand bytes.
fn doubled(n: usize) -> TermRef {
    let one = |v: TermRef, body: TermRef| {
        mk(Term::Let { mult: Mult::Many, name: "x".into(), ty: Some(gl("i64")), val: v, body, run: vow_core::Run::Here, span: Span::NONE })
    };
    let twice = (0..n).fold(var(0), |t, _| one(app(gl("i64.add"), &[var(0), var(0)]), t));
    one(int(3), twice)
}

#[test]
fn large_and_deep_terms_end() {
    let is = |t: TermRef| function("f", vec![], eq(gl("i64"), t, int(5)), refl(gl("i64"), int(5)));
    let deep = |n: usize| (0..n).fold(int(1), |t, _| app(gl("i64.add"), &[int(1), t]));
    let run = move || {
        for (what, d) in [("doubled", is(doubled(60))), ("deep", is(deep(2500))), ("deeper", is(deep(40_000)))] {
            let said = judge(what, std::slice::from_ref(&d));
            assert!(said.len() == 1 && said[0].0 != "proved", "{what}: {said:?}");
        }
    };
    // Writing such a term and giving it back takes stack, too.
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// Bytes that no compiler wrote. The program ends in order, and says that it cannot read them or what it thinks of the rest.
#[test]
fn any_bytes_end() {
    let dir = TempDir::new("bytes");
    let good = vow_core::written::write(&attacks(), &Reasons::new()).0;
    let mut texts: Vec<Vec<u8>> = vec![Vec::new(), good[..11].to_vec(), b"vow-core 4\n".to_vec()];
    let mut rng = Rng(0xB17E);
    for i in 0..120 {
        let mut b = good.clone();
        for _ in 0..[1, 3, 40][i % 3] {
            let at = rng.below(b.len());
            b[at] = [rng.below(256) as u8, 0xff, 0][rng.below(3)];
        }
        if i % 4 == 0 {
            b.truncate(rng.below(good.len()));
        }
        texts.push(b);
    }
    let mut ends = BTreeMap::new();
    for (i, t) in texts.iter().enumerate() {
        let file = dir.path(&format!("{i}.core"));
        std::fs::write(&file, t).expect("write");
        let r = check_file(&file);
        assert!(matches!(r.status, Some(0..=2)), "text {i}: {:?} {}", r.status, r.stderr);
        if i < 3 {
            assert_eq!(r.status, Some(2), "text {i}");
        }
        *ends.entry(r.status).or_insert(0) += 1;
    }
    println!("{ends:?}");
    assert_eq!(run_cmd(Command::new(checker()).arg(dir.path("none")), Duration::from_secs(9)).status, Some(2));
}

/// `vow core`: what it says, and that it does not write over the program.
#[test]
fn core_writes_a_file() {
    let dir = TempDir::new("core");
    let (file, out) = (dir.path("p.vow"), dir.path("p.core"));
    std::fs::write(&file, "fn f(x: i64) -> i64 { x }\nproc main() -> i64 { f(0) }\n").expect("write");
    let r = vow(&["core", s(&file), "-o", s(&out)]);
    assert_eq!(r.status, Some(0), "{}", r.stderr);
    assert!(r.stdout.contains(" declarations, "), "{}", r.stdout);
    let first = std::fs::read(&out).expect("read");
    assert!(first.starts_with(vow_core::written::MAGIC));
    assert_eq!(vow(&["core", s(&file), "-o", s(&out)]).status, Some(0));
    assert_eq!(first, std::fs::read(&out).expect("read"), "the same program gives other bytes");
    assert_ne!(vow(&["core", s(&file), "-o", s(&file)]).status, Some(0));
    std::fs::write(&file, "fn f(x: i64) -> Bool { x }\n").expect("write");
    let bad = vow(&["core", s(&file), "-o", s(&dir.path("bad.core"))]);
    assert_eq!(bad.status, Some(1));
    assert!(bad.stderr.contains("E2002") && !dir.path("bad.core").exists(), "{}", bad.stderr);
}

/// The declarations of a program as the second checker gets them.
fn declarations(file: &str) -> Vec<Decl> {
    let p = real::Program { name: file.into(), sources: vec![real::read(&repo(file))], file: true };
    real::elaborate(&p).unwrap_or_else(|| panic!("{file} does not parse")).decls
}

/// `vow core` has a reason for each `auto` that somebody can meet: the second checker found it on its way.
#[test]
fn every_auto_has_its_reason() {
    fn autos(t: &TermRef, all: &mut HashSet<usize>) {
        if matches!(**t, Term::Auto { .. }) {
            all.insert(vow_core::written::address(t));
        }
        children(t).iter().for_each(|c| autos(c, all));
    }
    for file in ["examples/nat.vow", "examples/bank.vow"] {
        let decls = declarations(file);
        let mut all = HashSet::new();
        decls.iter().for_each(|d| {
            map_terms(d, &mut |t| {
                autos(t, &mut all);
                t.clone()
            });
        });
        let reasons = reasons(&decls);
        let known: HashSet<usize> = reasons.keys().map(|(at, _)| *at).filter(|at| all.contains(at)).collect();
        let equal = reasons.values().filter(|r| matches!(r, Reason::Equal)).count();
        let forms = |f: u8| reasons.values().filter(|r| matches!(r, Reason::Facts { form, .. } if *form == f)).count();
        println!(
            "{file}: {} of {} with a reason; {equal} equal, by form {:?}",
            known.len(),
            all.len(),
            [forms(0), forms(1), forms(2), forms(3)]
        );
        assert!(all.len() > 100 && known.len() == all.len(), "{file}: {} of {} have a reason", known.len(), all.len());
        assert!(equal > 0 && forms(0) > 0);
    }
}

// ----- The rules -----

/// What `vow check` refuses in `text`, a program beside rules.vow: the `fn`s in which it finds errors.
fn refused_with(text: &str, rules: &str) -> BTreeSet<String> {
    refused_beside(text, "rules.vow", rules)
}

/// The same with `rules` in place of this file of `apps/vcheck`.
fn refused_beside(text: &str, of: &str, rules: &str) -> BTreeSet<String> {
    let dir = TempDir::new("forged");
    for f in common::vow_files(&repo("apps/vcheck")) {
        std::fs::copy(&f, dir.path(s(Path::new(f.file_name().expect("a name"))))).expect("copy");
    }
    std::fs::write(dir.path(of), rules).expect("write");
    let file = dir.path("forged.vow");
    std::fs::write(&file, text).expect("write");
    let r = vow(&["check", s(&file)]);
    let lines: Vec<&str> = text.lines().collect();
    let mut found = BTreeSet::new();
    for l in r.stderr.lines().chain(r.stdout.lines()).filter(|l| l.contains(": error[")) {
        assert!(l.contains("forged.vow:") && l.contains("error[E2035]"), "another error: {l}");
        let at: usize = l.split("forged.vow:").nth(1).and_then(|l| l.split(':').next()?.parse().ok()).expect("a line");
        let head = lines[..at].iter().rev().find_map(|l| l.strip_prefix("fn ")).expect("a fn");
        found.insert(head.split('(').next().expect("a name").to_string());
    }
    assert_eq!(r.status == Some(0), found.is_empty(), "{}", r.stderr);
    found
}

/// Ways in which older versions of the rules made `true` and `false` equal, step by step, and others: `vow check` refuses each
/// `fn` that begins with `bad` and nothing else. Without the condition on what a step makes they would be right.
#[test]
fn forged_derivations_fail() {
    let text = include_str!("vcheck/forged.txt");
    let rules = std::fs::read_to_string(repo("apps/vcheck/rules.vow")).expect("rules");
    let bad: BTreeSet<String> = text.lines().filter_map(|l| Some(format!("bad{}", l.strip_prefix("fn bad")?.split('(').next()?))).collect();
    assert!(bad.len() >= 10);
    assert_eq!(refused_with(text, &rules), bad);
    let step = "step => tt.steps(l, g, a, b) && tt.fine(b, tt.wide(g))";
    assert_eq!(rules.matches(step).count(), 1);
    let weak = refused_with(text, &rules.replace(step, "step => tt.steps(l, g, a, b)"));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    assert_eq!(gone, ["bad_lost_arms", "bad_no_arm", "bad_one_down", "bad_wrapped"]);
    let place = "(tt.due(l) <= 0 || tt.Def.fills(d)) && ";
    assert_eq!(rules.matches(place).count(), 1);
    let weak = refused_with(text, &rules.replace(place, ""));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    assert_eq!(gone, ["bad_data_between", "bad_hidden_arrow"]);
    let plan = "&& tt.follows(l, ts, tt.picked(g, vs), a, p),";
    assert_eq!(rules.matches(plan).count(), 1);
    let weak = refused_with(text, &rules.replace(plan, ","));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    assert_eq!(gone, ["bad_clash", "bad_cut", "bad_free", "bad_less", "bad_never", "bad_no_steps", "bad_no_variable", "bad_turned"]);
    let is = " && tt.Term.eq(ty, tt.unfolded(fty, b, n, m, of)),";
    assert_eq!(rules.matches(is).count(), 1);
    let weak = refused_with(text, &rules.replace(is, ","));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    assert_eq!(gone, ["bad_unfold"]);
    // The condition on the body of a function that has no measure, and the one on a value whose type is another one but for marks.
    let owned = "\n        && tt.owned_well(\n          tt.Defs.more(tt.Def.given(ty, tt.Body.some(n)), l), tt.closed(ty, b, n), ty, n, n\n        ) == tt.Sure.yes";
    assert_eq!(rules.matches(owned).count(), 1);
    let weak = refused_with(text, &rules.replace(owned, ""));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    let lost = ["bad_owner_hidden", "bad_owner_lent", "bad_owner_lost", "bad_owner_of_bool", "bad_owner_returns", "bad_owner_twice"];
    assert_eq!(gone, lost);
    let alike = "tt.lent_alike(l, proof, tt.until_case(t), b, a) && ";
    assert_eq!(rules.matches(alike).count(), 1);
    let weak = refused_with(text, &rules.replace(alike, ""));
    let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
    assert_eq!(gone, ["bad_mark"]);
}

/// The conditions of the rules about procs and loops, each left out alone, and the derivations that are right without it.
#[test]
fn each_condition_on_a_statement_is_needed() {
    let text = include_str!("vcheck/forged.txt");
    let rules = std::fs::read_to_string(repo("apps/vcheck/rules.vow")).expect("rules");
    let bad: BTreeSet<String> = text.lines().filter_map(|l| Some(format!("bad{}", l.strip_prefix("fn bad")?.split('(').next()?))).collect();
    let cases: [(&str, &str, &[&str]); 15] = [
        // No statement in a proof, and none in a `fn`. Then what this rests on: no name of a `proc`, no call that gives a statement, and no value as one.
        (
            "!proof && tt.Def.acts_now(d)",
            "tt.Def.acts_now(d)",
            &["bad_call_in_proof", "bad_proc_in_proof", "bad_round_in_proof", "bad_statement_in_proof"],
        ),
        (
            "!proof && tt.Def.acts_now(d)",
            "!proof",
            &[
                "bad_call_in_fn",
                "bad_falls_calls",
                "bad_falls_gives",
                "bad_falls_statement",
                "bad_fn_calls",
                "bad_fn_gives",
                "bad_fn_statement",
                "bad_proc_in_fn",
            ],
        ),
        ("tt.acting(l, proof) && tt.Def.is_proc(", "tt.Def.is_proc(", &["bad_proc_in_fn", "bad_proc_in_proof"]),
        ("\n          && (!tt.is_effect(a) || tt.acting(l, proof))", "", &["bad_call_in_fn", "bad_call_in_proof"]),
        (
            "tt.acting(l, proof) && tt.Term.eq(a, tt.effect(b))",
            "tt.Term.eq(a, tt.effect(b))",
            &["bad_falls_gives", "bad_falls_statement", "bad_fn_gives", "bad_fn_statement"],
        ),
        ("tt.acting(l, proof) && !(k == tt.Mark.erased)", "tt.acting(l, proof)", &["bad_statement_for_proof"]),
        ("tt.fine(t, 0) && tt.in_place(t, out) }", "tt.fine(t, 0) }", &["bad_alias"]),
        (" && tt.turns(c, n)", "", &["bad_round_ends", "bad_round_goes_on"]),
        ("tt.goes_on_for(c, n, m) && ", "", &["bad_round_part", "bad_round_part_none", "bad_round_reason"]),
        (
            "    lam(_, _, _) => tt.onward(\n      tt.shift(a, n, 0), n, tt.shift(tt.peeled(m, n), n, n), tt.shift(tt.peeled(m, n), n, 0)\n    ),\n",
            "",
            &["bad_round_by_plain"],
        ),
        ("tt.says_why(m) && ", "", &["bad_ends_round"]),
        (
            "\n        && tt.all_end(tt.Defs.more(tt.Def.given(ty, tt.Body.acts(n, false, true)), l), b, -1),",
            ",",
            &["bad_lasts_calls", "bad_lasts_itself"],
        ),
        // The first is that of a `proc` without a measure.
        ("&& tt.is_effect(tt.after(ty, n))\n        && tt.holds(\n          tt.Defs.more(tt.Def.given(ty, tt.Body.acts(n, false, true)), l), q", "&& tt.holds(\n          tt.Defs.more(tt.Def.given(ty, tt.Body.acts(n, false, true)), l), q", &["bad_lasts_value"]),
        ("tt.all_end(l, b, tt.size(l)) && ", "", &["bad_ends_calls", "bad_ends_round"]),
        (
            "tt.all_end(l, b, tt.size(l)) && tt.ends(b, tt.size(l), n, on)",
            "tt.all_end(l, b, tt.size(l))",
            &["bad_ends_again", "bad_ends_falls"],
        ),
    ];
    weakened(text, &rules, &bad, &cases);
}

/// Each of `cases` is a condition in the rules, what is put in its place, and those of the `bad` derivations that are right then.
fn weakened(text: &str, rules: &str, bad: &BTreeSet<String>, cases: &[(&str, &str, &[&str])]) {
    weakened_in("rules.vow", text, rules, bad, cases);
}
fn weakened_in(of: &str, text: &str, rules: &str, bad: &BTreeSet<String>, cases: &[(&str, &str, &[&str])]) {
    let jobs = std::sync::Mutex::new(cases.iter());
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| loop {
                let Some((condition, without, right)) = jobs.lock().expect("jobs").next() else { return };
                assert_eq!(rules.matches(condition).count(), 1, "{condition}");
                let weak = refused_beside(text, of, &rules.replace(condition, without));
                let gone: Vec<&str> = bad.difference(&weak).map(String::as_str).collect();
                assert_eq!(gone, *right, "{condition}");
            });
        }
    });
}

/// Nothing that runs needs these files, so nothing else checks them: laws.vow says among others that `true` and `false` are not equal by the rules,
/// and once.vow that an owned variable is consumed once on each path.
#[test]
fn laws_stand() {
    let laws = [
        (
            "laws",
            &["each_stands", "only_constructors", "one_conv", "apart", "true_is_not_false", "shift_twice", "open_shift", "shift_inside"][..],
        ),
        ("once", &["use_fits", "every_round", "settled_once", "settled_lent", "param_once"]),
    ];
    for (name, laws) in laws {
        let file = repo(&format!("apps/vcheck/{name}.vow"));
        let r = vow(&["check", s(&file)]);
        assert_eq!(r.status, Some(0), "{}", r.stderr);
        assert!(r.stdout.contains("axioms used: none"), "{}", r.stdout);
        let text = std::fs::read_to_string(&file).expect("read");
        for law in laws {
            assert!(text.contains(&format!("\nfn tt.{law}(")), "{law}");
        }
    }
}

// ----- What the report says -----

/// `Q`, a type without a value that `ax` is said to have, and what somebody makes of it.
fn from_nothing() -> Vec<Decl> {
    let axiom = Decl::Axiom(AxiomDecl { name: "ax".into(), ty: gl("No"), span: Span::NONE });
    vec![
        data("No", vec![], Sort::Type(0), vec![]),
        data("Gone", vec![], Sort::Type(0), vec![("a", vec![]), ("b", vec![])]),
        data("P", vec![], Sort::Type(0), vec![]),
        axiom,
        function("bad", vec![], gl("No"), gl("ax")),
        function("lost", vec![param(Mult::Many, gl("Gone"))], gl("i64"), int(1)),
    ]
}

fn report(tag: &str, bytes: &[u8]) -> Out {
    let dir = TempDir::new(tag);
    let file = dir.path("text.core");
    std::fs::write(&file, bytes).expect("write");
    check_file(&file)
}

/// The place in the text of the only `what`.
fn place(bytes: &[u8], what: &[u8]) -> usize {
    let at: Vec<usize> = (0..=bytes.len() - what.len()).filter(|i| bytes[*i..].starts_with(what)).collect();
    assert_eq!(at.len(), 1, "{at:?}");
    at[0]
}

/// A declaration that cannot be read keeps its number, so that no later one gets it, and what a later one rests on is still said.
#[test]
fn an_unreadable_declaration_moves_nothing() {
    let (mut bytes, _) = vow_core::written::write(&from_nothing(), &Reasons::new());
    let whole = verdicts(&report("whole", &bytes).stdout);
    assert!(whole.iter().any(|v| v.1 == "bad" && v.0 == "proved" && v.2 == "uses axioms"), "{whole:?}");
    // Past the first line and the names, then past the first declaration.
    let size = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().expect("four")) as usize;
    let names = "vow-core 1\n".len();
    let after_names = (0..size(&bytes, names)).fold(names + 4, |at, _| at + 4 + size(&bytes, at));
    let first = after_names + 4;
    let second = first + 4 + size(&bytes, first);
    // The name of the last constructor is wrong, so that all others were read before.
    let end = second + 4 + size(&bytes, second);
    bytes[end - 8..end - 4].copy_from_slice(&[0xff; 4]);
    bytes[end - 4..end].copy_from_slice(&[0xff; 4]);
    let r = report("unread", &bytes);
    assert_eq!(r.status, Some(1), "{} {}", r.stdout, r.stderr);
    let said = verdicts(&r.stdout);
    let of = |name: &str| said.iter().filter(|v| v.1 == name).map(|v| (v.0.as_str(), v.2.as_str())).collect::<Vec<_>>();
    assert_eq!(of("Gone"), [("refused", "cannot be read")]);
    assert_eq!(of("P"), [("proved", "")]);
    assert_eq!(of("bad"), [("proved", "uses axioms")]);
    assert_eq!(of("lost"), [("out", "uses Gone")]);
}

/// A name stands for one declaration, and is no line of the report.
#[test]
fn names_that_mislead_are_refused() {
    let (bytes, _) = vow_core::written::write(&from_nothing(), &Reasons::new());
    let mut twice = bytes.clone();
    let (at, no) = (place(&bytes, b"\x01\0\0\0P"), place(&bytes, b"\x02\0\0\0No"));
    twice.splice(at..at + 5, bytes[no..no + 6].iter().copied());
    let r = report("twice", &twice);
    assert_eq!(r.status, Some(2), "{}", r.stdout);
    assert!(!r.stdout.contains("proved bad"), "{}", r.stdout);
    for bad in ["bad\nproved x", "bad: uses axioms", "a\r", "a\u{7f}", "a\u{85}", "\u{202e}a"] {
        let (bytes, _) = vow_core::written::write(&[data(bad, vec![], Sort::Type(0), vec![])], &Reasons::new());
        let r = report("name", &bytes);
        assert_eq!(r.status, Some(2), "{bad:?}: {}", r.stdout);
        assert!(!r.stdout.contains("proved x") && !r.stdout.contains("proved bad"), "{bad:?}: {}", r.stdout);
        assert!(r.stderr.contains("a name in it has a colon or a byte that is no printable ASCII"), "{bad:?}: {}", r.stderr);
    }
    // That of a benchmark has spaces in it.
    let (bytes, _) = vow_core::written::write(&[data("bench \"fill 1000\"", vec![], Sort::Type(0), vec![])], &Reasons::new());
    let r = report("bench", &bytes);
    assert_eq!(r.status, Some(0), "{}", r.stdout);
    assert!(r.stdout.lines().any(|l| l == "proved bench \"fill 1000\""), "{}", r.stdout);
}

/// What a declaration rests on is named, also if others stand between them, and whether that was refused.
#[test]
fn what_was_refused_is_named() {
    let f = |name: &str, body: TermRef| function(name, vec![], gl("i64"), body);
    let decls = [f("bad", gl("Bool.true")), f("user", gl("bad")), f("main", gl("user")), f("free", int(1))];
    let said = judge("rests", &decls);
    let of = |name: &str| said.iter().find(|v| v.1 == name).map(|v| (v.0.as_str(), v.2.as_str()));
    assert_eq!(of("bad"), Some(("refused", "")), "{said:?}");
    assert_eq!(of("user"), Some(("proved", "uses bad, which was refused")), "{said:?}");
    assert_eq!(of("main"), Some(("proved", "uses bad, which was refused")), "{said:?}");
    assert_eq!(of("free"), Some(("proved", "")), "{said:?}");
}

/// A `proc` that says of its end what no version of the format has.
#[test]
fn an_unknown_claim_is_not_read() {
    let Decl::Fn(f) = function("loops", vec![], gl("i64"), int(1)) else { unreachable!() };
    let proc = Decl::Fn(FnDecl { kind: FnKind::Proc, ..f });
    let (bytes, _) = vow_core::written::write(&[proc], &Reasons::new());
    // Behind the kind of the declaration, its name, and its bits: 1, it is a `proc`.
    let at = place(&bytes, b"\x01\0\0\0\0\x01\0") + 6;
    for (says, want) in
        [(0, "proved loops"), (1, "proved loops"), (3, "refused loops: cannot be read"), (255, "refused loops: cannot be read")]
    {
        let mut b = bytes.clone();
        b[at] = says;
        let r = report("claim", &b);
        assert!(r.stdout.lines().any(|l| l == want), "{says}: {}", r.stdout);
    }
    // The same of a loop: `loop (i: i64 = 0) -> i64 { break(i) }`. 3: it may go on for ever, which is no claim.
    let var0 = vow_core::LoopVar { mult: Mult::Many, name: "i".into(), ty: gl("i64"), init: int(0), span: Span::NONE };
    let stop = mk(Term::Break { value: var(0), span: Span::NONE });
    let round = mk(Term::Loop { vars: vec![var0], ret: gl("i64"), ends: vow_core::Rounds::Unsaid, body: stop, span: Span::NONE });
    let Decl::Fn(f) = function("loops", vec![], gl("i64"), round) else { unreachable!() };
    let proc = Decl::Fn(FnDecl { kind: FnKind::Proc, ..f });
    let (bytes, _) = vow_core::written::write(&[proc], &Reasons::new());
    let at = place(&bytes, b"\0\x06\0\0\0\0\0\0\x02\0\0\0");
    for (says, want) in
        [(0, "proved loops"), (3, "proved loops"), (4, "refused loops: cannot be read"), (255, "refused loops: cannot be read")]
    {
        let mut b = bytes.clone();
        b[at] = says;
        let r = report("claim", &b);
        assert!(r.stdout.lines().any(|l| l == want), "{says}: {}", r.stdout);
    }
}

/// A file of another version is refused by its number, and the message says what to do.
#[test]
fn a_file_of_another_version_is_refused() {
    let (bytes, _) = vow_core::written::write(&from_nothing(), &Reasons::new());
    for (version, is) in [("4", true), ("6", true), ("12", true), ("5x", false), ("", false)] {
        let old = [format!("vow-core {version}\n").as_bytes(), &bytes["vow-core 5\n".len()..]].concat();
        let r = report("version", &old);
        assert_eq!(r.status, Some(2), "{version}: {}", r.stdout);
        let says = format!("has version {version} of the format, and this program reads version 5; write it again with `vow core`");
        assert_eq!(r.stderr.contains(&says), is, "{version}: {}", r.stderr);
    }
}

/// A `match` rests on what the constructors of its type rest on.
#[test]
fn a_match_rests_on_its_constructors() {
    let q = Decl::Axiom(AxiomDecl { name: "Q".into(), ty: ty(0), span: Span::NONE });
    let of_d = |body: TermRef| case(var(0), gl("D"), None, gl("i64"), &[("mk", 1, body)]);
    let decls = vec![
        q,
        data("D", vec![], Sort::Type(0), vec![("mk", vec![param(Mult::Many, gl("Q"))])]),
        function("g", vec![param(Mult::Many, gl("D"))], gl("i64"), of_d(int(1))),
        function("same", vec![param(Mult::Many, gl("D"))], gl("D"), var(0)),
    ];
    let said = judge("rests", &decls);
    let of = |name: &str| said.iter().find(|v| v.1 == name).map(|v| (v.0.as_str(), v.2.as_str()));
    assert_eq!(of("g"), Some(("proved", "uses axioms")), "{said:?}");
    assert_eq!(of("same"), Some(("proved", "")), "{said:?}");
}

// ----- Plans -----

/// The names that begin with `unplanned` are those for which there is no plan.
#[test]
fn small_plans_are_followed() {
    let decls = declarations("crates/cli/tests/vcheck/plans.vow");
    let all: HashSet<&str> = include_str!("vcheck/plans.vow").lines().filter_map(|l| l.strip_prefix("fn ")?.split('(').next()).collect();
    let said: Vec<_> = judge("plans", &decls).into_iter().filter(|v| all.contains(&*v.1)).collect();
    assert_eq!(said.len(), all.len());
    for (kind, name, why) in said {
        let want = if name.starts_with("unplanned") { ("not judged", "`auto`") } else { ("proved", "") };
        assert_eq!((&*kind, &*why), want, "{name}");
    }
}

/// One `auto` in two functions with other goals, whose types are computed first: what is written for one of them is not taken for the other.
#[test]
fn an_auto_that_is_shared_refuses_nothing() {
    let decls = declarations("crates/cli/tests/vcheck/plans.vow");
    let of = |name: &str| {
        let f = decls.iter().find_map(|d| if let Decl::Fn(f) = d { (&*f.name == name).then_some(f) } else { None });
        f.unwrap_or_else(|| panic!("no {name}")).clone()
    };
    let (first, mut second) = (of("computed_fact"), of("computed_fact"));
    let under = |a: u32, b: u32| app(gl("Under"), &[var(a), var(b)]);
    (second.name, second.ret) = ("computed_same".into(), under(2, 1));
    let mut all: Vec<Decl> = decls.iter().filter(|d| !d.name().starts_with("computed_")).cloned().collect();
    all.extend([Decl::Fn(first.clone()), Decl::Fn(second)]);
    let said = judge("shared", &all);
    let kinds: Vec<_> = said.iter().filter(|v| v.1.starts_with("computed_")).map(|v| &*v.0).collect();
    assert_eq!(kinds, ["not judged", "not judged"], "{said:?}");
    // Twice with one goal it has one reason.
    let mut twin = first.clone();
    twin.name = "computed_twin".into();
    let n = all.len();
    all.truncate(n - 1);
    all.push(Decl::Fn(twin));
    let said = judge("twice", &all);
    let kinds: Vec<_> = said.iter().filter(|v| v.1.starts_with("computed_")).map(|v| &*v.0).collect();
    assert_eq!(kinds, ["proved", "proved"], "{said:?}");
}

/// `t` in terms of its own, so that a reason for an `auto` in it is for no other.
fn fresh(t: &TermRef) -> TermRef {
    let c = children(t);
    if c.is_empty() {
        Rc::new((**t).clone())
    } else {
        with_children(t, c.iter().map(fresh).collect())
    }
}

/// The `auto`s of `t`, from left to right.
fn autos_of(t: &TermRef, all: &mut Vec<usize>) {
    if matches!(**t, Term::Auto { .. }) {
        all.push(vow_core::written::address(t));
    }
    children(t).iter().for_each(|c| autos_of(c, all));
}

/// `b == true` as a type becomes `b == false`, and the other way round.
fn opposite(t: &TermRef) -> Option<TermRef> {
    let Term::Eq { ty, lhs, rhs, span } = &**t else { return None };
    let Term::Global { name, .. } = &**rhs else { return None };
    let other = match &**name {
        "Bool.true" => "Bool.false",
        "Bool.false" => "Bool.true",
        _ => return None,
    };
    Some(Rc::new(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: gl(other), span: *span }))
}

/// Plans with changed bytes. They never prove the opposite of what they are for, and what they are for is proved or not judged.
#[test]
fn damaged_plans_prove_nothing_false() {
    let decls = declarations("crates/cli/tests/vcheck/plans.vow");
    let known = reasons(&decls);
    let mut rng = Rng(0x91A5);
    let (mut all, mut said) = (decls.clone(), Reasons::new());
    for d in &decls {
        let Decl::Fn(f) = d else { continue };
        // `never` has facts that cannot hold together, and anything follows from them.
        if !include_str!("vcheck/plans.vow").contains(&format!("\nfn {}(", f.name)) || &*f.name == "never" {
            continue;
        }
        let body = &f.body;
        for i in 0..80 {
            let mut twin = f.clone();
            let no = opposite(&f.ret).filter(|_| i % 4 != 0);
            twin.name = format!("{}~{}{i}", f.name, if no.is_some() { "no" } else { "yes" }).as_str().into();
            twin.ret = no.unwrap_or_else(|| f.ret.clone());
            let new = fresh(body);
            let (mut old_autos, mut new_autos) = (Vec::new(), Vec::new());
            autos_of(body, &mut old_autos);
            autos_of(&new, &mut new_autos);
            twin.body = new;
            for ((at, scope), reason) in &known {
                let Some(n) = old_autos.iter().position(|a| a == at) else { continue };
                let mut reason = reason.clone();
                if let Reason::Facts { plan: Some(plan), .. } = &mut reason {
                    for _ in 0..i % 5 {
                        let at = rng.below(plan.len());
                        match rng.below(4) {
                            0 => plan[at] = plan[at].wrapping_add(1),
                            1 => plan[at] = u8::try_from(rng.below(21)).expect("small"),
                            2 => plan[at] = 255,
                            _ => plan.truncate(at + 1),
                        }
                    }
                }
                said.insert((new_autos[n], *scope), reason);
            }
            all.push(Decl::Fn(twin));
        }
    }
    let dir = TempDir::new("plans");
    let file = dir.path("text.core");
    std::fs::write(&file, vow_core::written::write(&all, &said).0).expect("write");
    let r = check_file(&file);
    assert_eq!(r.status, Some(0), "{}", r.stderr);
    let (mut yes, mut no) = ((0, 0), 0);
    for (kind, name, _) in verdicts(&r.stdout).iter().filter(|v| v.1.contains('~')) {
        assert!(kind == "proved" || kind == "not judged", "{kind} {name}");
        if name.contains("~no") {
            assert_eq!(kind, "not judged", "{name}");
            no += 1;
        } else if kind == "proved" {
            yes.0 += 1;
        } else {
            yes.1 += 1;
        }
    }
    println!("{} still proved, {} not judged; of the opposites {no} not judged", yes.0, yes.1);
    assert!(yes.0 > 50 && yes.1 > 50 && no > 500, "{yes:?} {no}");
}

/// Each function of `i64` that computes, as LANGUAGE.md 5.2 has it: `None` for a division by 0.
fn by_the_language(op: &str, x: i64, y: i64) -> Option<TermRef> {
    let (a, b) = (i128::from(x), i128::from(y));
    let truth = |t: bool| Some(gl(if t { "Bool.true" } else { "Bool.false" }));
    let fits = |r: i128| truth((-(1i128 << 63)..1i128 << 63).contains(&r));
    // Around 2^64, between the ends.
    let around = |r: i128| ((r + (1i128 << 63)).rem_euclid(1i128 << 64) - (1i128 << 63)) as i64;
    let bits = |f: fn(bool, bool) -> bool| (0..64).filter(|i| f(x >> i & 1 == 1, y >> i & 1 == 1)).fold(0u64, |r, i| r | 1 << i) as i64;
    let far = 1i128 << b.rem_euclid(64);
    Some(int(match op {
        "add" | "add_or_stop" | "add_exact" => around(a + b),
        "sub" | "sub_or_stop" | "sub_exact" => around(a - b),
        "mul" | "mul_or_stop" | "mul_exact" => around(a * b),
        "and" => bits(|p, q| p && q),
        "or" => bits(|p, q| p || q),
        "xor" => bits(|p, q| p != q),
        "shl" => around(a * far),
        "shr_u" => around(a.rem_euclid(1i128 << 64) / far),
        "shr_s" => around(a.div_euclid(far)),
        "div" | "rem" if y == 0 => return None,
        // Toward 0, and the remainder has the sign of `x`.
        "div" => around(a.signum() * b.signum() * (a.abs() / b.abs())),
        "rem" => around(a.signum() * (a.abs() % b.abs())),
        "eq" => return truth(a == b),
        "lt" => return truth(a < b),
        "le" => return truth(a <= b),
        "add_fits" => return fits(a + b),
        "sub_fits" => return fits(a - b),
        "mul_fits" => return fits(a * b),
        _ => panic!("{op}"),
    }))
}

/// Every function of `i64` by its name, on numbers and at the ends: the checker proves what the language says that it gives, and no other result.
#[test]
fn each_operation_gives_what_the_language_says() {
    const OPS: [&str; 23] = [
        "add",
        "sub",
        "mul",
        "and",
        "or",
        "xor",
        "shl",
        "shr_u",
        "shr_s",
        "eq",
        "lt",
        "le",
        "add_fits",
        "sub_fits",
        "mul_fits",
        "add_or_stop",
        "sub_or_stop",
        "mul_or_stop",
        "div",
        "rem",
        "add_exact",
        "sub_exact",
        "mul_exact",
    ];
    let numbers = [
        (7, 5),
        (-7, 5),
        (7, -5),
        (0, 1),
        (3, 0),
        (5, 5),
        (i64::MAX, 1),
        (i64::MIN, -1),
        (i64::MIN, 1),
        (i64::MAX, 65),
        (1 << 40, 1 << 23),
    ];
    let (mut decls, mut want) = (Vec::new(), BTreeMap::new());
    for op in OPS {
        for (i, (x, y)) in numbers.into_iter().enumerate() {
            let Some(is) = by_the_language(op, x, y) else { continue };
            let truth = matches!(*is, Term::Global { .. });
            let mut args = vec![int(x), int(y)];
            // The proof that the third argument is.
            if op.ends_with("_exact") {
                if !matches!(&*by_the_language(&op.replace("exact", "fits"), x, y).expect("a truth value"), Term::Global { name, .. } if &**name == "Bool.true")
                {
                    continue;
                }
                args.push(refl(gl("Bool"), gl("Bool.true")));
            } else if ["div", "rem"].contains(&op) {
                args.push(refl(gl("Bool"), gl("Bool.false")));
            }
            let t = || gl(if truth { "Bool" } else { "i64" });
            let other = match &*is {
                Term::Int { value, .. } => int(value.wrapping_add(1)),
                Term::Global { name, .. } => gl(if &**name == "Bool.true" { "Bool.false" } else { "Bool.true" }),
                _ => panic!("a number or a truth value"),
            };
            for (name, value, kind) in [("is", is, "proved"), ("not", other, "refused")] {
                let name = format!("{op}.{name}{i}");
                decls.push(function(&name, vec![], eq(t(), app(gl(&format!("i64.{op}")), &args), value.clone()), refl(t(), value)));
                want.insert(name, kind);
            }
        }
    }
    let said = judge("operations", &decls);
    let of: BTreeMap<_, _> = said.iter().map(|v| (v.1.as_str(), v.0.as_str())).collect();
    let wrong: Vec<_> = want.iter().filter(|(n, k)| of.get(n.as_str()) != Some(*k)).map(|(n, k)| (n, k, of.get(n.as_str()))).collect();
    assert!(wrong.is_empty() && want.len() > 400, "{} of {}: {wrong:?}", wrong.len(), want.len());
}

/// `x + 3`, `x - 3` and `x * 3` for an unknown `x`, each written with the three functions that there are for it. A plan for one of the three
/// results proves it of these, and of nothing else.
#[test]
fn a_plan_reads_each_operation_as_the_language_says() {
    let x = || var(1);
    let forms = ["", "_or_stop", "_exact"];
    let results = [
        ("add", app(gl("i64.add"), &[int(3), x()])),
        ("sub", app(gl("i64.add"), &[int(-3), x()])),
        ("mul", app(gl("i64.add"), &[x(), app(gl("i64.add"), &[x(), x()])])),
    ];
    let lemma = |form: &str, op: &str, result: &TermRef, name: &str| {
        let fits = eq(gl("Bool"), app(gl(&format!("i64.{op}_fits")), &[var(0), int(3)]), gl("Bool.true"));
        let mut args = vec![x(), int(3)];
        args.extend((form == "_exact").then(|| var(0)));
        let auto = mk(Term::Auto { span: Span::NONE });
        let goal = eq(gl("i64"), app(gl(&format!("i64.{op}{form}")), &args), fresh(result));
        function(name, vec![param(Mult::Many, gl("i64")), param(Mult::Ghost, fits)], goal, auto)
    };
    let auto_of = |d: &Decl| match d {
        Decl::Fn(f) => (vow_core::written::address(&f.body), 2),
        _ => panic!("a function"),
    };
    let right: Vec<Decl> = forms
        .iter()
        .flat_map(|f| results.iter().map(move |(op, r)| (f, op, r)))
        .map(|(f, op, r)| lemma(f, op, r, &format!("{op}{f}")))
        .collect();
    let known = reasons(&right);
    let (mut all, mut said) = (Vec::new(), Reasons::new());
    for (n, d) in right.iter().enumerate() {
        let plan = known.get(&auto_of(d)).unwrap_or_else(|| panic!("no reason for {}", d.name()));
        assert!(matches!(plan, Reason::Facts { plan: Some(_), .. }), "no plan for {}: {plan:?}", d.name());
        let (made, result) = &results[n % 3];
        for form in forms {
            for op in ["add", "sub", "mul"] {
                let d = lemma(form, op, result, &format!("{}.{op}{form}{n}", if op == *made { "yes" } else { "no" }));
                said.insert(auto_of(&d), plan.clone());
                all.push(d);
            }
        }
    }
    let r = report("meaning", &vow_core::written::write(&all, &said).0);
    let said = verdicts(&r.stdout);
    let (yes, no): (Vec<_>, Vec<_>) = said.iter().filter(|v| v.1.contains('.')).partition(|v| v.1.starts_with("yes."));
    assert!(yes.len() == 27 && yes.iter().all(|v| v.0 == "proved"), "{yes:?}");
    let no: Vec<_> = no.into_iter().filter(|v| v.1.starts_with("no.")).collect();
    assert!(no.len() == 54 && no.iter().all(|v| v.0 == "not judged" && v.2 == "`auto`"), "{no:?}");
}

/// How small and how large `&`, shifts, quotients and remainders by a number get. The plan for one of them is tried on all of them, and on bounds
/// that are wrong by one: what is proved has no counterexample among numbers at the ends of `i64` and around each power of 2.
#[test]
fn bounds_of_bits_and_quotients_are_true() {
    const OPS: [&str; 6] = ["and", "shl", "shr_u", "shr_s", "div", "rem"];
    let near = |n: i64| [n.wrapping_sub(1), n, n.wrapping_add(1)];
    let mut numbers: Vec<i64> = (0..64).flat_map(|i| near(1 << i)).chain((0..64).flat_map(|i| near((1i64 << i).wrapping_neg()))).collect();
    numbers.extend((0..30).flat_map(|i| [i, -i, i64::MAX - i, i64::MIN + i]));
    let ends = |op: &str, k: i64| {
        let all = numbers.iter().filter_map(|x| match &*by_the_language(op, *x, k)? {
            Term::Int { value, .. } => Some(*value),
            _ => None,
        });
        all.fold(None, |e: Option<(i64, i64)>, n| Some(e.map_or((n, n), |(a, b)| (a.min(n), b.max(n)))))
    };
    let goal = |name: String, op: &str, k: i64, bound: i64, low: bool| {
        let mut args = vec![var(0), int(k)];
        args.extend(["div", "rem"].contains(&op).then(|| refl(gl("Bool"), gl("Bool.false"))));
        let (n, b) = (app(gl(&format!("i64.{op}")), &args), int(bound));
        let said = app(gl("i64.le"), &if low { [b, n] } else { [n, b] });
        function(&name, vec![param(Mult::Many, gl("i64"))], eq(gl("Bool"), said, gl("Bool.true")), mk(Term::Auto { span: Span::NONE }))
    };
    let auto_of = |d: &Decl| match d {
        Decl::Fn(f) => (vow_core::written::address(&f.body), 1),
        _ => panic!("a function"),
    };
    let (mut all, mut said, mut want) = (Vec::new(), Reasons::new(), BTreeMap::new());
    for k in [i64::MIN, -255, -10, -1, 1, 2, 7, 10, 48, 56, 63, 64, 65, 255, 65535, i64::MAX] {
        for low in [true, false] {
            let end = |op: &str| ends(op, k).map(|(a, b)| if low { a } else { b }).expect("a number");
            let right: Vec<Decl> = OPS.iter().map(|op| goal(format!("{op}.{k}.{low}"), op, k, end(op), low)).collect();
            let known = reasons(&right);
            for (from, d) in OPS.iter().zip(&right) {
                let Some(plan) = known.get(&auto_of(d)) else { continue };
                if !matches!(plan, Reason::Facts { plan: Some(_), .. }) {
                    // The writer has none for `shl` alone, for a number below 0, and for shifts by more than 63.
                    assert!(k < 0 || *from == "shl" || k > 63 && from.starts_with("sh"), "no plan for {}: {plan:?}", d.name());
                    continue;
                }
                for op in OPS {
                    for by in [0, 1] {
                        let name = format!("{op}.{k}.{low}.{from}.{by}");
                        let bound = end(from).wrapping_add(if low { by } else { -by });
                        let truth = if low { bound <= end(op) } else { end(op) <= bound };
                        let d = goal(name.clone(), op, k, bound, low);
                        said.insert(auto_of(&d), plan.clone());
                        all.push(d);
                        want.insert(name, (truth, op == *from && by == 0));
                    }
                }
            }
        }
    }
    let r = report("bits", &vow_core::written::write(&all, &said).0);
    let (mut own, mut no) = (0, 0);
    for (kind, name, why) in verdicts(&r.stdout) {
        let Some((truth, is)) = want.get(&name) else { continue };
        assert!(kind == "proved" || kind == "not judged" && why == "`auto`", "{kind} {name}: {why}");
        assert!(kind != "proved" || *truth, "{name} is false and was proved");
        assert!(kind == "proved" || !is, "{name} has a plan and was not proved");
        own += usize::from(*is);
        no += usize::from(!truth);
    }
    println!("{own} bounds proved, {no} false ones not judged");
    assert!(own > 100 && no > 500, "{own} {no}");
}

/// Plans in plans: up to 96 the checker follows them, and beyond it says that it does not judge them, however many there are.
#[test]
fn plans_in_plans_end() {
    let decls = declarations("crates/cli/tests/vcheck/plans.vow");
    let known = reasons(&decls);
    let f = decls.iter().find_map(|d| if let Decl::Fn(f) = d { (&*f.name == "order").then_some(f) } else { None }).expect("order");
    let ((_, scope), reason) = known.iter().find(|((at, _), _)| *at == vow_core::written::address(&f.body)).expect("a reason");
    let Reason::Facts { plan: Some(plan), .. } = reason else { panic!("no plan") };
    // The facts, 5 bytes each, and the terms, 4 bytes each.
    let facts = 1 + usize::from(plan[0]) * 5;
    let (head, steps) = plan.split_at(facts + 1 + usize::from(plan[facts]) * 4);
    // `0 <= 0`, or not: then `1 <= 0`, which cannot be.
    const CUT: [u8; 2] = [14, 0];
    const WRONG: [u8; 5] = [9, 0, 0, 0, 0];
    // The condition of the goal, which is the last fact, holds or not.
    const CASES: [u8; 6] = [15, 0, 0, 0, 0, 0];
    let first = |n: usize| [CUT.repeat(n), steps.to_vec(), WRONG.repeat(n)].concat();
    let second = |n: usize| [[&CUT, steps].concat().repeat(n), WRONG.to_vec()].concat();
    let plans = [
        ("first96", first(96), true),
        ("second96", second(96), true),
        ("first97", first(97), false),
        ("second97", second(97), false),
        ("first2000", first(2000), false),
        ("second2000", second(2000), false),
        ("cut50000", CUT.repeat(50_000), false),
        ("cases2000", CASES.repeat(2000), false),
        ("cases50000", CASES.repeat(50_000), false),
        // Many steps one after the other: `1 <= 0` is not among them.
        ("steps1900", [[4u8].repeat(1900), steps.to_vec()].concat(), true),
        ("steps50000", [4u8].repeat(50_000), false),
        ("steps_in_cuts", [[4u8].repeat(1500), CUT.repeat(96), [4u8].repeat(3000)].concat(), false),
    ];
    // Each in a file of its own: one that ends the program would hide what the others do.
    for (name, steps, proved) in plans {
        let mut twin = f.clone();
        (twin.name, twin.body) = (name.into(), fresh(&f.body));
        let mut reason = reason.clone();
        if let Reason::Facts { plan, .. } = &mut reason {
            *plan = Some([head, &steps].concat());
        }
        let said = Reasons::from([((vow_core::written::address(&twin.body), *scope), reason)]);
        let r = report("nested", &vow_core::written::write(&[Decl::Fn(twin)], &said).0);
        assert_eq!(r.status, Some(0), "{name}: {} {}", r.stdout, r.stderr);
        let said = verdicts(&r.stdout);
        let v = said.iter().find(|v| v.1 == name).unwrap_or_else(|| panic!("{name}"));
        assert_eq!(v.0, if proved { "proved" } else { "not judged" }, "{name}: {}", v.2);
    }
}

/// The deeper an `auto` stands, the fewer steps its plan may have: both take of the same stack.
#[test]
fn long_plans_in_deep_terms_end() {
    let run = || {
        let (mut all, mut said) = (Vec::new(), Reasons::new());
        for lets in [0, 500, 1000, 1500, 2000, 2500, 3000, 4000, 5000] {
            for (i, steps) in [vec![4u8; 50_000], [14u8, 0].repeat(96).into_iter().chain([4; 50_000]).collect()].into_iter().enumerate() {
                let auto = mk(Term::Auto { span: Span::NONE });
                said.insert(
                    (vow_core::written::address(&auto), lets),
                    Reason::Facts { form: 1, facts: vec![], certificate: vec![], plan: Some([vec![0, 0], steps].concat()) },
                );
                let one = |body: TermRef, _| {
                    let (name, ty, run) = ("x".into(), Some(gl("i64")), vow_core::Run::Here);
                    mk(Term::Let { mult: Mult::Many, name, ty, val: int(1), body, run, span: Span::NONE })
                };
                let goal = eq(gl("Bool"), app(gl("i64.lt"), &[int(5), int(3)]), gl("Bool.true"));
                all.push(function(&format!("deep{lets}.{i}"), vec![], goal, (0..lets).fold(auto, one)));
            }
        }
        let r = report("deep_plans", &vow_core::written::write(&all, &said).0);
        assert_eq!(r.status, Some(0), "{} {}", r.stdout, r.stderr);
        let said: Vec<_> = verdicts(&r.stdout).into_iter().filter(|v| v.1.starts_with("deep")).collect();
        assert!(said.len() == all.len() && said.iter().all(|v| v.0 == "not judged"), "{said:?}");
    };
    // Writing such a term and giving it back takes stack, too.
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

// ----- Measures -----

/// The places of what `t` has a reason for, from left to right: each `auto`, each loop, each `continue`, and each call of `name`.
fn marks(t: &TermRef, name: &str, all: &mut Vec<usize>) {
    let mut head = t;
    while let Term::App { fun, .. } = &**head {
        head = fun;
    }
    let called = !std::ptr::eq(head, t) && matches!(&**head, Term::Global { name: f, .. } if **f == *name);
    if called || matches!(**t, Term::Auto { .. } | Term::Loop { .. } | Term::Continue { .. }) {
        all.push(vow_core::written::address(t));
    }
    if called {
        let mut t = t;
        while let Term::App { fun, arg, .. } = &**t {
            marks(arg, name, all);
            t = fun;
        }
    } else {
        children(t).iter().for_each(|c| marks(c, name, all));
    }
}

/// `m`, with the reasons that were found for `d`, each in the place that it had.
fn with_reasons_of(d: &FnDecl, m: &FnDecl, known: &Reasons, said: &mut Reasons) -> Option<FnDecl> {
    let mut m = m.clone();
    m.body = fresh(&m.body);
    let (mut old, mut new) = (Vec::new(), Vec::new());
    marks(&d.body, &d.name, &mut old);
    marks(&m.body, &m.name, &mut new);
    if old.len() != new.len() {
        return None;
    }
    for ((at, scope), reason) in known {
        if let Some(n) = old.iter().position(|a| a == at) {
            said.insert((new[n], *scope), reason.clone());
        }
    }
    Some(m)
}

const FALLS: &str = "crates/cli/tests/vcheck/falls.vow";

fn falling() -> HashSet<&'static str> {
    include_str!("vcheck/falls.vow").lines().filter_map(|l| l.strip_prefix("fn ")?.split('(').next()).collect()
}

fn judge_with(tag: &str, decls: &[Decl], said: &Reasons) -> Vec<(String, String, String)> {
    let dir = TempDir::new(tag);
    let file = dir.path("text.core");
    std::fs::write(&file, vow_core::written::write(decls, said).0).expect("write");
    let r = check_file(&file);
    assert!(matches!(r.status, Some(0 | 1)), "{tag}: {:?} {}", r.status, r.stderr);
    verdicts(&r.stdout)
}

#[test]
fn measures_that_fall_are_followed() {
    let all = falling();
    let said: Vec<_> = judge("falls", &declarations(FALLS)).into_iter().filter(|v| all.contains(&*v.1)).collect();
    assert_eq!(said.len(), all.len());
    for (kind, name, why) in &said {
        assert_eq!((&**kind, &**why), ("proved", ""), "{name}");
    }
    // The functions of the library that say what these are equal to.
    let whole = judge("unfold", &declarations(FALLS));
    assert!(whole.iter().any(|v| v.1 == "sum.unfold" && v.0 == "proved"), "{whole:?}");
}

/// Functions with a measure that were damaged at random, with the reasons that hold for what they were: a program that lies about why it ends.
/// Those that the third checker takes, the second takes too.
#[test]
fn damaged_measures_prove_nothing_false() {
    let decls = declarations(FALLS);
    let known = reasons(&decls);
    let (pools, names) = (pools(&decls), falling());
    let mut rng = Rng(0xDEC5);
    let (mut second, mut all, mut said, mut made) = (Rechecker::new(), Vec::new(), known.clone(), Vec::new());
    for d in &decls {
        let of = |d: &Decl| if let Decl::Fn(f) = d { Some(f.clone()).filter(|f| f.decreases.is_some()) } else { None };
        if let Some(f) = of(d).filter(|f| names.contains(&*f.name)) {
            for i in 0..150 {
                let op = ["change-int", "change-int", "swap-args", "perturb-measure", "replace-subterm", "change-global"][i % 6];
                let Some(m) = mutate(&mut rng, d, &pools, op).as_ref().and_then(of) else { continue };
                let Decl::Fn(m) = rename(&Decl::Fn(m), &format!("{}~{i}", f.name)) else { unreachable!() };
                let Some(m) = with_reasons_of(&f, &m, &known, &mut said) else { continue };
                let m = Decl::Fn(m);
                made.push((m.name().to_string(), second.add(&m).is_ok(), format!("{m:?}")));
                all.push(m);
            }
        }
        let _ = second.add(d);
        all.push(d.clone());
    }
    let third: BTreeMap<_, _> = judge_with("measures", &all, &said).into_iter().map(|v| (v.1, v.0)).collect();
    let (mut both, mut neither, mut only_second) = (0, 0, 0);
    for (name, right, text) in made {
        match (third[&name] == "proved", right) {
            (true, false) => panic!("the third checker takes `{name}`: {}", &text[..text.len().min(3000)]),
            (true, true) => both += 1,
            (false, false) => neither += 1,
            (false, true) => only_second += 1,
        }
    }
    println!("both accept {both}, neither {neither}, only the second {only_second}");
    assert!(both > 50 && neither > 300, "{both} {neither}");
}

/// Functions without an end that have a measure. Each is written with every reason that some call in falls.vow has, and with
/// `refl` in the place of a plan.
#[test]
fn measures_that_do_not_fall_are_refused() {
    let (many, ghost) = (Mult::Many, Mult::Ghost);
    let (no, i64t) = (|| gl("No"), || gl("i64"));
    let is = |op: &str, a: TermRef, b: TermRef| eq(gl("Bool"), app(gl(op), &[a, b]), gl("Bool.true"));
    let sub = |a: TermRef, b: i64| app(gl("i64.sub"), &[a, int(b)]);
    let with = |name: &str, params: Vec<Param>, ret: TermRef, measure: TermRef, body: TermRef| {
        let Decl::Fn(mut f) = function(name, params, ret, body) else { unreachable!() };
        f.decreases = Some(measure);
        f
    };
    let n = || vec![param(many, i64t())];
    // `n` and that it is at least 0.
    let from_0 = || vec![param(many, i64t()), param(ghost, is("i64.le", int(0), var(0)))];
    let auto = || Rc::new(Term::Auto { span: Span::NONE });
    let on = |f: &str, x: TermRef| app(gl(f), &[x]);
    let bad = vec![
        with("bad_same", n(), no(), var(0), on("bad_same", var(0))),
        with("bad_up", n(), no(), var(0), on("bad_up", sub(var(0), -1))),
        // The measure falls for ever, and wraps at the smallest number.
        with("bad_negative", n(), no(), var(0), on("bad_negative", sub(var(0), 1))),
        with("bad_wraps", n(), no(), app(gl("i64.sub"), &[int(0), var(0)]), on("bad_wraps", sub(var(0), -1))),
        with("bad_constant", n(), no(), int(5), on("bad_constant", sub(var(0), 1))),
        with("bad_other_variable", from_0(), no(), var(1), app(gl("bad_other_variable"), &[var(1), auto()])),
        with("bad_at_0", from_0(), no(), var(1), app(gl("bad_at_0"), &[sub(var(1), 1), auto()])),
        with("bad_measure", n(), no(), gl("Bool.true"), on("bad_measure", sub(var(0), 1))),
        with("bad_measure_outside", n(), no(), var(1), on("bad_measure_outside", sub(var(0), 1))),
        with("bad_nothing", vec![], no(), int(0), gl("bad_nothing")),
        // As a value, in a function, in a proof, in a type.
        with("bad_as_value", n(), no(), var(0), app(lam(many, pi(many, i64t(), no()), app(var(0), &[var(1)])), &[gl("bad_as_value")])),
        with("bad_in_function", n(), no(), var(0), app(lam(many, i64t(), on("bad_in_function", var(0))), &[var(0)])),
        with("bad_in_proof", n(), no(), var(0), app(lam(ghost, no(), var(0)), &[on("bad_in_proof", var(0))])),
        with(
            "bad_in_type",
            n(),
            no(),
            var(0),
            app(
                lam(many, eq(no(), on("bad_in_type", var(0)), on("bad_in_type", var(0))), on("bad_in_type", var(1))),
                &[refl(no(), on("bad_in_type", var(0)))],
            ),
        ),
        with("bad_in_its_type", n(), eq(i64t(), on("bad_in_its_type", var(0)), int(1)), var(0), on("bad_in_its_type", var(0))),
        with(
            "bad_in_its_parameter",
            vec![param(many, eq(no(), gl("bad_in_its_parameter"), gl("bad_in_its_parameter")))],
            no(),
            int(0),
            on("bad_in_its_parameter", var(0)),
        ),
    ];
    let decls = declarations(FALLS);
    let known = reasons(&decls);
    let mut whys: Vec<Reason> = known.values().filter(|r| matches!(r, Reason::Falls(_))).cloned().collect();
    assert!(whys.len() >= 10, "{}", whys.len());
    whys.push(Reason::Falls(Box::new([Some(Reason::Equal), Some(Reason::Equal)])));
    // Each is right about one of the two.
    let one = whys.clone();
    whys.extend(one.iter().filter_map(|r| {
        if let Reason::Falls(two) = r {
            Some(Reason::Falls(Box::new([two[1].clone(), two[0].clone()])))
        } else {
            None
        }
    }));
    let (mut all, mut said) = (decls, known);
    all.push(data("No", vec![], Sort::Type(0), vec![]));
    let mut second = Rechecker::new();
    for d in &all {
        let _ = second.add(d);
    }
    let mut count = 0;
    for f in &bad {
        assert!(second.add(&Decl::Fn(f.clone())).is_err(), "the second checker takes `{}`", f.name);
        for (i, why) in whys.iter().enumerate() {
            let Decl::Fn(mut twin) = rename(&Decl::Fn(f.clone()), &format!("{}~{i}", f.name)) else { unreachable!() };
            twin.body = fresh(&twin.body);
            let mut calls = Vec::new();
            marks(&twin.body, &twin.name, &mut calls);
            for at in calls {
                (0..8).for_each(|scope| _ = said.insert((at, scope), why.clone()));
            }
            all.push(Decl::Fn(twin));
            count += 1;
        }
    }
    let third = judge_with("no_end", &all, &said);
    let of: Vec<_> = third.iter().filter(|v| v.1.starts_with("bad")).collect();
    assert_eq!(of.len(), count);
    for v in of {
        assert_ne!(v.0, "proved", "{v:?}");
    }
}

/// `f.unfold` has the measure three times for each call in the body, and an argument for each parameter in each of them. A small file can
/// ask for more nodes than memory has. The equation is left out then, and the function itself is judged by its own size.
#[test]
fn equations_that_are_too_large_are_left_out() {
    /// The sum of `2^n` terms `t`.
    fn sum(n: u32, t: &TermRef) -> TermRef {
        (0..n).fold(t.clone(), |t, _| app(gl("i64.add"), &[t.clone(), t]))
    }
    // `typed`: behind the parameters one more, a fact `T <= T` for a sum `T` of `2^typed` numbers.
    let with = |name: &str, params: usize, typed: Option<u32>, measure: TermRef, body: TermRef| {
        let mut all = vec![param(Mult::Many, gl("i64")); params];
        all.extend(typed.map(|n| {
            let t = sum(n, &var(0));
            param(Mult::Ghost, eq(gl("Bool"), app(gl("i64.le"), &[t.clone(), t]), gl("Bool.true")))
        }));
        let Decl::Fn(mut f) = function(name, all, gl("i64"), body) else { unreachable!() };
        f.decreases = Some(measure);
        Decl::Fn(f)
    };
    let call = |name: &str, params: usize| app(gl(name), &vec![var(0); params]);
    let run = move || {
        // 4,096 calls and a measure of 8,191 nodes: about 100 million. The same with such a type. And 3,000 parameters, of which each call has
        // one more than the one before.
        for (what, params, typed, m, calls) in
            [("many", 1, None, 11, 12), ("typed", 1, Some(12), 0, 12), ("wide", 3000, None, 0, 0), ("small", 1, Some(2), 2, 2)]
        {
            let given = params + usize::from(typed.is_some());
            let f = with("f", params, typed, sum(m, &var(given as u32 - 1)), sum(calls, &call("f", given)));
            // The reader makes `f.unfold` if something has its name.
            let all = [f, function("user", vec![], gl("i64"), gl("f.unfold"))];
            // Building it is not what is measured.
            checker();
            let from = std::time::Instant::now();
            let said = judge_with(what, &all, &Reasons::new());
            let of = |name: &str| said.iter().find(|v| v.1 == name).unwrap_or_else(|| panic!("{what}: nothing about {name}: {said:?}"));
            assert_ne!(of("f").0, "proved", "{what}: {said:?}");
            let large = (of("f.unfold").0.as_str(), of("f.unfold").2.as_str()) == ("out", "too large");
            assert_eq!(large, what != "small", "{what}: {said:?}");
            assert!(from.elapsed().as_secs() < 20, "{what} took {:?}", from.elapsed());
            println!("{what}: {:?}", from.elapsed());
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// Of functions that call each other nothing is said yet, whether each falls or only one.
#[test]
fn a_group_with_measures_is_not_judged() {
    let member = |name: &str, other: &str, by: i64| {
        let call = app(gl(other), &[app(gl("i64.sub"), &[var(0), int(by)])]);
        let Decl::Fn(mut f) = function(name, vec![param(Mult::Many, gl("i64"))], gl("No"), call) else { unreachable!() };
        if name.starts_with("bad_proc") {
            (f.kind, f.ends) = (FnKind::Proc, Ends::Always);
        }
        f.decreases = Some(var(0));
        f
    };
    let group = |a: &str, b: &str, by: i64| {
        let (first, rest) = (member(a, b, 1), vec![member(b, a, by)]);
        Decl::Rec(vow_core::RecDecl { first, rest, span: Span::NONE })
    };
    let decls = [
        data("No", vec![], Sort::Type(0), vec![]),
        group("bad_a", "bad_b", 0),
        group("bad_c", "bad_d", 1),
        group("bad_proc_a", "bad_proc_b", 0),
        group("bad_proc_c", "bad_proc_d", 1),
    ];
    let said = judge("groups", &decls);
    let of: Vec<_> = said.iter().filter(|v| v.1.starts_with("bad")).collect();
    assert_eq!(of.len(), 8, "{said:?}");
    assert!(of.iter().any(|v| v.1 == "bad_proc_d" && v.0 == "not judged" && v.2 == "that it ends"), "{said:?}");
    assert!(of.iter().all(|v| v.0 != "proved"), "{said:?}");
}
