//! Test 4: totality. Adversarial and random declarations of the right shape (out-of-range
//! indices, missing globals, absurd depth, exponential reductions) always get an answer
//! within a time bound, never a panic or a stack overflow. Exhausted limits are reported
//! as `E2690`/`E2691`, which mean "not verified".

mod common;

#[path = "../../kernel/tests/common/mod.rs"]
#[allow(unused_imports, clippy::duplicated_attributes)]
mod kc;

use std::rc::Rc;
use std::time::{Duration, Instant};

use common::terms::*;
use kc::{ap, data, eq, func, p, x};
use vow_core::{Arm, Decl, FnDecl, FnKind, Motive, Mult, Param, Span, Term, TermRef};
use vow_recheck::Rechecker;

fn timed(rc: &mut Rechecker, d: &Decl, limit: Duration) -> Result<(), Vec<vow_core::Diag>> {
    let t = Instant::now();
    let r = rc.add(d);
    let e = t.elapsed();
    assert!(e < limit, "`{}` took {e:?} (limit {limit:?})", d.name());
    r
}

fn fn_decl(name: &str, params: Vec<Param>, ret: TermRef, body: TermRef) -> Decl {
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Total,
        name: name.into(),
        params,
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

fn codes(r: &Result<(), Vec<vow_core::Diag>>) -> Vec<&'static str> {
    match r {
        Ok(()) => vec![],
        Err(d) => d.iter().map(|d| d.code).collect(),
    }
}

/// Runs `f` on a thread with a large stack: building and dropping 30,000-deep terms
/// recurses in `Rc`'s destructor, which is the caller's business, not the checker's.
fn big(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(1 << 28).spawn(f).unwrap().join().unwrap();
}

#[test]
fn too_deep_is_refused_quickly() {
    big(too_deep);
}

fn too_deep() {
    let mut rc = Rechecker::new();
    let mut t = gl("i64");
    for _ in 0..30_000 {
        t = mk(Term::Pi { mult: Mult::Many, name: "x".into(), dom: gl("i64"), cod: t, span: Span::NONE });
    }
    let d = fn_decl("deep", vec![], mk(Term::Type { level: 0, span: Span::NONE }), t);
    let r = timed(&mut rc, &d, Duration::from_secs(10));
    assert_eq!(codes(&r), vec!["E2690"]);
}

#[test]
fn deep_but_allowed_terms_are_checked() {
    big(deep_allowed);
}

fn deep_allowed() {
    // 15,000 nested additions and 15,000 nested lets: accepted, no stack overflow.
    let mut rc = Rechecker::new();
    let mut t = int(1);
    for _ in 0..15_000 {
        t = app(gl("i64.add"), &[int(1), t]);
    }
    let d = fn_decl("sum", vec![], gl("i64"), t);
    timed(&mut rc, &d, Duration::from_secs(60)).expect("accepted");
    let mut l = var(0);
    for _ in 0..15_000 {
        l = mk(Term::Let {
            mult: Mult::Many,
            name: "a".into(),
            ty: Some(gl("i64")),
            val: int(2),
            body: l,
            span: Span::NONE,
            run: Default::default(),
        });
    }
    let l = mk(Term::Let {
        mult: Mult::Many,
        name: "a".into(),
        ty: Some(gl("i64")),
        val: int(2),
        body: l,
        span: Span::NONE,
        run: Default::default(),
    });
    let goal = mk(Term::Eq { ty: gl("i64"), lhs: l, rhs: int(2), span: Span::NONE });
    let proof = mk(Term::Refl { ty: gl("i64"), val: int(2), span: Span::NONE });
    let d2 = fn_decl("lets", vec![], goal, proof);
    timed(&mut rc, &d2, Duration::from_secs(60)).expect("accepted");
}

fn nat_prelude(rc: &mut Rechecker, env: &mut vow_kernel::Env) {
    let nat = data("Nat", vec![], 0, vec![("zero", vec![]), ("succ", vec![p("n", x("Nat"))])]);
    // twice(n) = 2n, pow2(n) = 2^n, by structural recursion.
    let twice_body = kc::mat(
        x("n"),
        vec![
            kc::arm("zero", &[], x("Nat.zero")),
            kc::arm("succ", &["m"], ap(x("Nat.succ"), vec![ap(x("Nat.succ"), vec![ap(x("twice"), vec![x("m")])])])),
        ],
    )
    .ret("_", x("Nat"));
    let twice = func("twice", vec![p("n", x("Nat"))], x("Nat"), twice_body);
    let pow_body = kc::mat(
        x("n"),
        vec![
            kc::arm("zero", &[], ap(x("Nat.succ"), vec![x("Nat.zero")])),
            kc::arm("succ", &["m"], ap(x("twice"), vec![ap(x("pow2"), vec![x("m")])])),
        ],
    )
    .ret("_", x("Nat"));
    let pow2 = func("pow2", vec![p("n", x("Nat"))], x("Nat"), pow_body);
    // tower(n, y) = 2^n * (y + 1).
    let tower_body = kc::mat(
        x("n"),
        vec![
            kc::arm("zero", &[], ap(x("Nat.succ"), vec![x("y")])),
            kc::arm("succ", &["m"], ap(x("twice"), vec![ap(x("tower"), vec![x("m"), x("y")])])),
        ],
    )
    .ret("_", x("Nat"));
    let tower = func("tower", vec![p("n", x("Nat")), p("y", x("Nat"))], x("Nat"), tower_body);
    for d in [nat, twice, pow2, tower] {
        let e = env.check_decl(&d).expect("kernel");
        rc.add(&e).expect("rechecker");
    }
}

fn numeral(n: u32) -> kc::N {
    (0..n).fold(x("Nat.zero"), |t, _| ap(x("Nat.succ"), vec![t]))
}

#[test]
fn exponential_reduction_gives_up() {
    let mut rc = Rechecker::new();
    let mut env = vow_kernel::Env::new();
    nat_prelude(&mut rc, &mut env);
    // pow2(40) and succ(pow2(40)) differ only after 2^40 steps of comparison. Each is one `succ` further in, which takes no level, so it is
    // the steps that run out. What has no free variables is reduced once.
    let big = ap(x("pow2"), vec![numeral(40)]);
    let goal = eq(x("Nat"), big.clone(), ap(x("Nat.succ"), vec![big.clone()]));
    let d = func("bad", vec![], goal, kc::refl(x("Nat"), big));
    let r = timed(&mut rc, &d, Duration::from_secs(300));
    assert_eq!(codes(&r), vec!["E2691"], "{r:?}");
    // With a parameter in it every use is reduced again: 20 s of processor time, so the limit leaves
    // room for a busy machine.
    let big = ap(x("tower"), vec![numeral(40), x("y")]);
    let goal = eq(x("Nat"), big.clone(), ap(x("Nat.succ"), vec![big.clone()]));
    let d = func("bad_too", vec![p("y", x("Nat"))], goal, kc::refl(x("Nat"), big));
    let r = timed(&mut rc, &d, Duration::from_secs(300));
    assert_eq!(codes(&r), vec!["E2691"], "{r:?}");
}

#[test]
fn extreme_values_are_handled() {
    let mut rc = Rechecker::new();
    let cases = vec![
        fn_decl("a", vec![], gl("i64"), var(u32::MAX)),
        fn_decl("b", vec![], gl("i64"), var(u32::MAX - 1)),
        fn_decl("c", vec![], mk(Term::Type { level: u32::MAX, span: Span::NONE }), gl("i64")),
        fn_decl("d", vec![], gl("i64"), app(gl("i64.div"), &[int(i64::MIN), int(-1), gl("nope")])),
        fn_decl("e", vec![], gl("missing"), gl("missing")),
        fn_decl("f", vec![], gl("i64"), mk(Term::Continue { args: vec![], span: Span::NONE })),
        fn_decl(
            "g",
            vec![],
            gl("i64"),
            mk(Term::Match { scrut: var(0), scrut_ty: None, eq_name: None, motive: None, arms: vec![], borrow: false, span: Span::NONE }),
        ),
        fn_decl(
            "h",
            vec![],
            gl("i64"),
            mk(Term::Match {
                scrut: gl("Bool.true"),
                scrut_ty: Some(gl("Bool")),
                eq_name: Some("h".into()),
                motive: Some(Motive { name: "z".into(), body: var(7) }),
                arms: vec![Arm { ctor: "true".into(), binders: vec!["q".into(); 3], mults: vec![], body: var(9), span: Span::NONE }],
                borrow: false,
                span: Span::NONE,
            }),
        ),
        fn_decl(
            "i",
            vec![],
            gl("i64"),
            mk(Term::Loop { vars: vec![], ret: var(4), ends: vow_core::Rounds::Unsaid, body: var(4), span: Span::NONE }),
        ),
    ];
    for d in &cases {
        let r = timed(&mut rc, d, Duration::from_secs(5));
        assert!(r.is_err(), "`{}` accepted", d.name());
    }
    // i64.div(MIN, -1) computes to MIN (5.2) when the proof is right.
    let nz = mk(Term::Refl { ty: gl("Bool"), val: gl("Bool.false"), span: Span::NONE });
    let goal = mk(Term::Eq {
        ty: gl("i64"),
        lhs: app(gl("i64.div"), &[int(i64::MIN), int(-1), nz.clone()]),
        rhs: int(i64::MIN),
        span: Span::NONE,
    });
    let d = fn_decl("divmin", vec![], goal, mk(Term::Refl { ty: gl("i64"), val: int(i64::MIN), span: Span::NONE }));
    timed(&mut rc, &d, Duration::from_secs(5)).expect("i64.div(MIN, -1) = MIN");
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

const GLOBALS: &[&str] = &["i64", "Bool", "Bool.true", "Bool.false", "Unit", "Unit.unit", "i64.add", "i64.lt", "io.print_i64", "nope"];

fn random_term(r: &mut Rng, depth: u32) -> TermRef {
    let leaf = depth == 0 || r.below(3) == 0;
    let k = if leaf { r.below(6) } else { 6 + r.below(11) };
    let m = [Mult::Ghost, Mult::Many, Mult::Linear, Mult::Ref][r.below(4) as usize];
    let d = depth.saturating_sub(1);
    let s = Span::NONE;
    mk(match k {
        0 => Term::Var { idx: r.below(6) as u32, span: s },
        1 => Term::Global { name: GLOBALS[r.below(GLOBALS.len() as u64) as usize].into(), span: s },
        2 => Term::Type { level: [0, 1, 2, u32::MAX - 1, u32::MAX][r.below(5) as usize], span: s },
        3 => Term::Int { value: [0, 1, -1, i64::MAX, i64::MIN][r.below(5) as usize], span: s },
        4 => Term::Auto { span: s },
        5 => Term::Own { span: s },
        6 => Term::Pi { mult: m, name: "x".into(), dom: random_term(r, d), cod: random_term(r, d), span: s },
        7 => Term::Lam { mult: m, name: "x".into(), dom: random_term(r, d), body: random_term(r, d), span: s },
        8 | 9 => Term::App { fun: random_term(r, d), arg: random_term(r, d), span: s },
        10 => Term::Let {
            mult: m,
            name: "x".into(),
            ty: if r.below(4) == 0 { None } else { Some(random_term(r, d)) },
            val: random_term(r, d),
            body: random_term(r, d),
            span: s,
            run: Default::default(),
        },
        11 => Term::Eq { ty: random_term(r, d), lhs: random_term(r, d), rhs: random_term(r, d), span: s },
        12 => Term::Refl { ty: random_term(r, d), val: random_term(r, d), span: s },
        13 => Term::EqElim {
            ty: random_term(r, d),
            lhs: random_term(r, d),
            rhs: random_term(r, d),
            motive: random_term(r, d),
            proof: random_term(r, d),
            base: random_term(r, d),
            span: s,
        },
        14 => Term::Match {
            scrut: random_term(r, d),
            scrut_ty: Some(random_term(r, d)),
            eq_name: if r.below(2) == 0 { Some("h".into()) } else { None },
            motive: Some(Motive { name: "z".into(), body: random_term(r, d) }),
            arms: ["true", "false"][..r.below(3) as usize]
                .iter()
                .map(|c| Arm { ctor: (*c).into(), binders: vec![], mults: vec![], body: random_term(r, d), span: s })
                .collect(),
            borrow: false,
            span: s,
        },
        15 => Term::Loop {
            vars: vec![vow_core::LoopVar { mult: m, name: "i".into(), ty: random_term(r, d), init: random_term(r, d), span: s }],
            ret: random_term(r, d),
            ends: match r.below(4) {
                0 => vow_core::Rounds::Unsaid,
                2 => vow_core::Rounds::Apart,
                1 => vow_core::Rounds::By(random_term(r, d)),
                _ => vow_core::Rounds::Forever,
            },
            body: random_term(r, d),
            span: s,
        },
        _ => Term::Break { value: random_term(r, d), span: s },
    })
}

#[test]
fn random_terms_always_answer() {
    let mut r = Rng(0x7074_A11E);
    let mut rc = Rechecker::new();
    let mut env = vow_kernel::Env::new();
    let (mut accepted, mut n) = (0, 0);
    let start = Instant::now();
    for i in 0..3_000 {
        let nparams = r.below(3) as usize;
        let params = (0..nparams)
            .map(|_| Param {
                mult: [Mult::Ghost, Mult::Many][r.below(2) as usize],
                name: "p".into(),
                ty: random_term(&mut r, 2),
                span: Span::NONE,
            })
            .collect();
        let kind = if r.below(4) == 0 { FnKind::Proc } else { FnKind::Total };
        let d = Decl::Fn(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind,
            name: format!("r{i}").into(),
            params,
            ret: random_term(&mut r, 3),
            body: random_term(&mut r, 5),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: if r.below(5) == 0 { Some(random_term(&mut r, 2)) } else { None },
            ends: [vow_core::Ends::Unsaid, vow_core::Ends::Always, vow_core::Ends::Forever][r.below(3) as usize],
            span: Span::NONE,
            lends: None,
        });
        n += 1;
        if timed(&mut rc, &d, Duration::from_secs(10)).is_ok() {
            accepted += 1;
            // Whatever the rechecker accepts, the kernel must accept too, but for a type where one that may be linear is
            // expected: the kernel is stricter there (LANGUAGE.md 7.1).
            let linear = matches!(&d, Decl::Fn(f) if matches!(&*f.ret, Term::Own { .. }));
            assert!(linear || env.check_decl(&d).is_ok(), "rechecker accepted, kernel rejected: {d:?}");
        }
    }
    eprintln!("random: {n} declarations, {accepted} accepted, {:?}", start.elapsed());
    let _ = Rc::new(0);
}
