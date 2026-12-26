//! A mutation fuzzer over checked declarations and random terms: the kernel must never
//! panic or hang on garbage or on mutated elaborated input. Found no bugs when run for
//! 120 000 iterations; the regular run keeps a smaller budget.

mod common;
use common::*;

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use vow_core::{Arm, AxiomDecl, CtorDecl, Decl, FnDecl, FnKind, Motive, Mult, Param, RecDecl, Run, Span, Term, TermRef};
use vow_kernel::Env;

// ---------------------------------------------------------------------------------
// 4. Mutation fuzzer: panics and hangs on garbage / mutated elaborated input.
// ---------------------------------------------------------------------------------

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.next() % n
        }
    }
    fn chance(&mut self, k: u64) -> bool {
        self.below(k) == 0
    }
}

const GLOBALS: &[&str] = &[
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "add",
    "Empty",
    "cong",
    "Bool",
    "Bool.true",
    "Bool.false",
    "Unit",
    "Unit.unit",
    "i64",
    "i64.add",
    "i64.div",
    "i64.rem",
    "i64.eq",
    "i64.lt",
    "io.print_i64",
    "nope",
    "f64",
    "f64.add",
    "f64.eq",
    "f64.to_bits",
    "Pair",
    "Pair.mk",
    "fst",
    "List",
    "List.nil",
    "List.cons",
    "len",
    "P",
    "pp",
];
const CTORS: &[&str] = &["zero", "succ", "true", "false", "unit", "mk", "nil", "cons", "bogus"];

fn sp() -> Span {
    Span::NONE
}

fn rand_run(r: &mut Rng) -> Run {
    [Run::Here, Run::WithNext, Run::Spawn][r.below(3) as usize]
}

fn rand_mult(r: &mut Rng) -> Mult {
    match r.below(8) {
        0..=2 => Mult::Ghost,
        3..=5 => Mult::Many,
        6 => Mult::Linear,
        _ => Mult::Ref,
    }
}

fn rand_term(r: &mut Rng, depth: u32) -> TermRef {
    let leaf = depth == 0 || r.chance(3);
    let t = if leaf {
        match r.below(10) {
            9 => Term::Float { bits: [0, 1 << 63, 1.0f64.to_bits(), f64::NAN.to_bits(), u64::MAX][r.below(5) as usize], span: sp() },
            6 => Term::Own { span: sp() },
            7 => Term::Str { bytes: b"a\"\x00"[..r.below(4) as usize].into(), span: sp() },
            8 => Term::Auto { span: sp() },
            0 => Term::Var { idx: if r.chance(8) { u32::MAX - r.below(3) as u32 } else { r.below(5) as u32 }, span: sp() },
            1 | 2 => Term::Global { name: GLOBALS[r.below(GLOBALS.len() as u64) as usize].into(), span: sp() },
            3 => Term::Type { level: if r.chance(4) { u32::MAX - r.below(3) as u32 } else { r.below(3) as u32 }, span: sp() },
            4 => Term::Int { value: [0, 1, -1, i64::MIN, i64::MAX][r.below(5) as usize], span: sp() },
            _ => Term::Hole { span: sp() },
        }
    } else {
        let d = depth - 1;
        match r.below(12) {
            9 => Term::Loop {
                vars: (0..r.below(3))
                    .map(|_| vow_core::LoopVar {
                        mult: rand_mult(r),
                        name: "v".into(),
                        ty: rand_term(r, d),
                        init: rand_term(r, d),
                        span: sp(),
                    })
                    .collect(),
                ret: rand_term(r, d),
                ends: match r.below(4) {
                    0 => vow_core::Rounds::Unsaid,
                    2 => vow_core::Rounds::Apart,
                    1 => vow_core::Rounds::By(rand_term(r, d)),
                    _ => vow_core::Rounds::Forever,
                },
                body: rand_term(r, d),
                span: sp(),
            },
            10 => Term::Continue { args: (0..r.below(3)).map(|_| rand_term(r, d)).collect(), span: sp() },
            11 => Term::Break { value: rand_term(r, d), span: sp() },
            0 => Term::Pi { mult: rand_mult(r), name: "a".into(), dom: rand_term(r, d), cod: rand_term(r, d), span: sp() },
            1 => Term::Lam { mult: rand_mult(r), name: "a".into(), dom: rand_term(r, d), body: rand_term(r, d), span: sp() },
            2 | 3 => Term::App { fun: rand_term(r, d), arg: rand_term(r, d), span: sp() },
            4 => Term::Let {
                mult: rand_mult(r),
                name: "l".into(),
                ty: if r.chance(2) { Some(rand_term(r, d)) } else { None },
                val: rand_term(r, d),
                body: rand_term(r, d),
                span: sp(),
                run: rand_run(r),
            },
            5 => Term::Eq { ty: rand_term(r, d), lhs: rand_term(r, d), rhs: rand_term(r, d), span: sp() },
            6 => Term::Refl { ty: rand_term(r, d), val: rand_term(r, d), span: sp() },
            7 => Term::EqElim {
                ty: rand_term(r, d),
                lhs: rand_term(r, d),
                rhs: rand_term(r, d),
                motive: rand_term(r, d),
                proof: rand_term(r, d),
                base: rand_term(r, d),
                span: sp(),
            },
            _ => {
                let n = r.below(4) as usize;
                let arms = (0..n)
                    .map(|_| Arm {
                        ctor: CTORS[r.below(CTORS.len() as u64) as usize].into(),
                        binders: (0..r.below(3)).map(|_| "f".into()).collect(),
                        mults: (0..r.below(3)).map(|_| rand_mult(r)).collect(),
                        body: rand_term(r, d),
                        span: sp(),
                    })
                    .collect();
                Term::Match {
                    scrut: rand_term(r, d),
                    scrut_ty: if r.chance(2) { Some(rand_term(r, d)) } else { None },
                    eq_name: if r.chance(2) { Some("h".into()) } else { None },
                    motive: if r.chance(2) { Some(Motive { name: "z".into(), body: rand_term(r, d) }) } else { None },
                    arms,
                    borrow: false,
                    span: sp(),
                }
            }
        }
    };
    Rc::new(t)
}

fn count(t: &Term) -> usize {
    1 + match t {
        Term::Pi { dom, cod: b, .. } | Term::Lam { dom, body: b, .. } => count(dom) + count(b),
        Term::App { fun, arg, .. } => count(fun) + count(arg),
        Term::Let { ty, val, body, .. } => ty.as_ref().map_or(0, |t| count(t)) + count(val) + count(body),
        Term::Eq { ty, lhs, rhs, .. } => count(ty) + count(lhs) + count(rhs),
        Term::Refl { ty, val, .. } => count(ty) + count(val),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => [ty, lhs, rhs, motive, proof, base].iter().map(|x| count(x)).sum(),
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            count(scrut)
                + scrut_ty.as_ref().map_or(0, |t| count(t))
                + motive.as_ref().map_or(0, |m| count(&m.body))
                + arms.iter().map(|a| count(&a.body)).sum::<usize>()
        }
        _ => 0,
    }
}

/// Small structural mutations at node number `target`.
fn mutate(r: &mut Rng, t: &TermRef, target: &mut isize) -> TermRef {
    if *target == 0 {
        *target = -1;
        return match (&**t, r.below(6)) {
            (Term::Var { idx, .. }, 0) => Rc::new(Term::Var { idx: idx.wrapping_add(1), span: sp() }),
            (Term::Var { idx, .. }, 1) => Rc::new(Term::Var { idx: idx.saturating_sub(1), span: sp() }),
            (Term::Pi { mult, name, dom, cod, span }, _) => Rc::new(Term::Pi {
                mult: if *mult == Mult::Ghost { Mult::Many } else { Mult::Ghost },
                name: name.clone(),
                dom: dom.clone(),
                cod: cod.clone(),
                span: *span,
            }),
            (Term::Lam { mult, name, dom, body, span }, _) => Rc::new(Term::Lam {
                mult: if *mult == Mult::Ghost { Mult::Many } else { Mult::Ghost },
                name: name.clone(),
                dom: dom.clone(),
                body: body.clone(),
                span: *span,
            }),
            (Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span }, k) => {
                let mut arms = arms.clone();
                if k == 0 && arms.len() > 1 {
                    arms.swap(0, 1);
                }
                if k == 1 {
                    arms.pop();
                }
                Rc::new(Term::Match {
                    scrut: scrut.clone(),
                    scrut_ty: if k == 2 { Some(rand_term(r, 1)) } else { scrut_ty.clone() },
                    eq_name: if k == 3 {
                        if eq_name.is_some() {
                            None
                        } else {
                            Some("h".into())
                        }
                    } else {
                        eq_name.clone()
                    },
                    motive: if k == 4 {
                        None
                    } else if k == 5 {
                        Some(Motive { name: "z".into(), body: rand_term(r, 1) })
                    } else {
                        motive.clone()
                    },
                    arms,
                    borrow: *borrow,
                    span: *span,
                })
            }
            _ => rand_term(r, 2),
        };
    }
    *target -= 1;
    let mut go = |x: &TermRef| mutate(r, x, target);
    Rc::new(match &**t {
        Term::Pi { mult, name, dom, cod, span } => {
            let dom = go(dom);
            let cod = go(cod);
            Term::Pi { mult: *mult, name: name.clone(), dom, cod, span: *span }
        }
        Term::Lam { mult, name, dom, body, span } => {
            let dom = go(dom);
            let body = go(body);
            Term::Lam { mult: *mult, name: name.clone(), dom, body, span: *span }
        }
        Term::App { fun, arg, span } => {
            let fun = go(fun);
            let arg = go(arg);
            Term::App { fun, arg, span: *span }
        }
        Term::Let { mult, name, ty, val, body, span, run } => {
            let ty = ty.as_ref().map(&mut go);
            let val = go(val);
            let body = go(body);
            Term::Let { mult: *mult, name: name.clone(), ty, val, body, span: *span, run: *run }
        }
        Term::Eq { ty, lhs, rhs, span } => {
            let a = go(ty);
            let b = go(lhs);
            let c = go(rhs);
            Term::Eq { ty: a, lhs: b, rhs: c, span: *span }
        }
        Term::Refl { ty, val, span } => {
            let a = go(ty);
            let b = go(val);
            Term::Refl { ty: a, val: b, span: *span }
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => {
            let a = go(ty);
            let b = go(lhs);
            let c = go(rhs);
            let d = go(motive);
            let e = go(proof);
            let f = go(base);
            Term::EqElim { ty: a, lhs: b, rhs: c, motive: d, proof: e, base: f, span: *span }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => {
            let scrut = go(scrut);
            let scrut_ty = scrut_ty.as_ref().map(&mut go);
            let motive = motive.as_ref().map(|m| Motive { name: m.name.clone(), body: go(&m.body) });
            let arms = arms
                .iter()
                .map(|a| Arm { ctor: a.ctor.clone(), binders: a.binders.clone(), mults: a.mults.clone(), body: go(&a.body), span: a.span })
                .collect();
            Term::Match { scrut, scrut_ty, eq_name: eq_name.clone(), motive, arms, borrow: *borrow, span: *span }
        }
        other => other.clone(),
    })
}

fn fuzz_prelude() -> (Env, Vec<Decl>) {
    let mut env = prelude();
    let mut seeds = Vec::new();
    for d in [
        data("Pair", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("a", x("A")), p("b", x("B"))])]),
        data("List", vec![p("A", typ())], 0, vec![("nil", vec![]), ("cons", vec![p("h", x("A")), p("t", ap(x("List"), vec![x("A")]))])]),
        func(
            "fst",
            vec![gp("A", typ()), gp("B", typ()), p("q", ap(x("Pair"), vec![x("A"), x("B")]))],
            x("A"),
            mat(x("q"), vec![arm("mk", &["a", "b"], x("a"))]),
        ),
        func(
            "len",
            vec![gp("A", typ()), p("l", ap(x("List"), vec![x("A")]))],
            x("Nat"),
            mat(x("l"), vec![arm("nil", &[], zero()), arm("cons", &["h", "t"], succ(ap(x("len"), vec![x("A"), x("t")])))]).with("e"),
        ),
        func(
            "P",
            vec![p("b", x("Bool"))],
            eq(x("Bool"), x("b"), x("b")),
            mat(x("b"), vec![arm("true", &[], refl(x("Bool"), x("Bool.true"))), arm("false", &[], refl(x("Bool"), x("Bool.false")))]),
        ),
        proc_("pp", vec![p("n", x("i64"))], x("i64"), let_("u", ap(x("io.print_i64"), vec![x("n")]), ap(x("pp"), vec![x("n")]))),
    ] {
        seeds.push(ok(&mut env, d));
    }
    for n in ["add", "cong", "Nat"] {
        seeds.push(env.decl(n).unwrap().clone());
    }
    // Not in the environment: the changed group keeps its names.
    seeds.push(rec_(vec![
        proc_("ping", vec![p("n", x("i64"))], x("i64"), let_("u", ap(x("pong"), vec![x("n"), refl(x("i64"), x("n"))]), x("u"))),
        proc_("pong", vec![p("n", x("i64")), gp("h", eq(x("i64"), x("n"), x("n")))], x("i64"), ap(x("ping"), vec![x("n")])),
    ]));
    (env, seeds)
}

fn mutate_decl(r: &mut Rng, d: &Decl, name: &str) -> Decl {
    match d {
        Decl::Fn(f) => {
            let mut f = f.clone();
            f.name = name.into();
            if r.chance(4) {
                f.kind = if f.kind == FnKind::Proc { FnKind::Total } else { FnKind::Proc };
            }
            let rounds = 1 + r.below(3);
            for _ in 0..rounds {
                let which = r.below(f.params.len() as u64 + 3) as usize;
                if which < f.params.len() {
                    let mut tg = r.below(count(&f.params[which].ty) as u64) as isize;
                    f.params[which].ty = mutate(r, &f.params[which].ty, &mut tg);
                    if r.chance(3) {
                        f.params[which].mult = rand_mult(r);
                    }
                } else if which == f.params.len() {
                    let mut tg = r.below(count(&f.ret) as u64) as isize;
                    f.ret = mutate(r, &f.ret, &mut tg);
                } else {
                    let mut tg = r.below(count(&f.body) as u64) as isize;
                    f.body = mutate(r, &f.body, &mut tg);
                }
            }
            // Self-reference so recursion paths get exercised.
            if r.chance(3) {
                f.body = rename(&f.body, d.name(), name);
            }
            Decl::Fn(f)
        }
        Decl::Data(dd) => {
            let mut dd = dd.clone();
            dd.name = name.into();
            if r.chance(5) {
                dd.sort = [
                    vow_core::Sort::Type(0),
                    vow_core::Sort::Type(1),
                    vow_core::Sort::Type(u32::MAX),
                    vow_core::Sort::Type(u32::MAX - 1),
                    vow_core::Sort::Own,
                ][r.below(5) as usize];
            }
            for c in &mut dd.ctors {
                for f in &mut c.fields {
                    f.ty = rename(&f.ty, d.name(), name);
                    if r.chance(2) {
                        let mut tg = r.below(count(&f.ty) as u64) as isize;
                        f.ty = mutate(r, &f.ty, &mut tg);
                    }
                }
            }
            if r.chance(4) {
                dd.ctors.push(CtorDecl {
                    name: "extra".into(),
                    fields: vec![Param { mult: rand_mult(r), name: "q".into(), ty: rand_term(r, 3), span: sp() }],
                    span: sp(),
                });
            }
            Decl::Data(dd)
        }
        // One member is changed. Now and then the group is left with it alone, or has it twice.
        Decl::Rec(g) => {
            let mut members: Vec<FnDecl> = g.members().cloned().collect();
            let i = r.below(members.len() as u64) as usize;
            let own = members[i].name.clone();
            if let Decl::Fn(f) = mutate_decl(r, &Decl::Fn(members[i].clone()), &own) {
                members[i] = f;
            }
            match r.below(12) {
                0 => members = vec![members.swap_remove(i)],
                1 => members.push(members[i].clone()),
                _ => {}
            }
            let first = members.remove(0);
            Decl::Rec(RecDecl { first, rest: members, span: g.span })
        }
        Decl::Axiom(a) => Decl::Axiom(AxiomDecl { name: name.into(), ..a.clone() }),
        other => other.clone(),
    }
}

fn rename(t: &TermRef, from: &str, to: &str) -> TermRef {
    let mut tg = -1isize;
    // Reuse mutate's traversal shape by a dedicated walk.
    fn go(t: &TermRef, from: &str, to: &str) -> TermRef {
        let g = |x: &TermRef| go(x, from, to);
        Rc::new(match &**t {
            Term::Global { name, span } if &**name == from => Term::Global { name: to.into(), span: *span },
            Term::Pi { mult, name, dom, cod, span } => Term::Pi { mult: *mult, name: name.clone(), dom: g(dom), cod: g(cod), span: *span },
            Term::Lam { mult, name, dom, body, span } => {
                Term::Lam { mult: *mult, name: name.clone(), dom: g(dom), body: g(body), span: *span }
            }
            Term::App { fun, arg, span } => Term::App { fun: g(fun), arg: g(arg), span: *span },
            Term::Let { mult, name, ty, val, body, span, run } => {
                Term::Let { mult: *mult, name: name.clone(), ty: ty.as_ref().map(g), val: g(val), body: g(body), span: *span, run: *run }
            }
            Term::Eq { ty, lhs, rhs, span } => Term::Eq { ty: g(ty), lhs: g(lhs), rhs: g(rhs), span: *span },
            Term::Refl { ty, val, span } => Term::Refl { ty: g(ty), val: g(val), span: *span },
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => {
                Term::EqElim { ty: g(ty), lhs: g(lhs), rhs: g(rhs), motive: g(motive), proof: g(proof), base: g(base), span: *span }
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => Term::Match {
                scrut: g(scrut),
                scrut_ty: scrut_ty.as_ref().map(g),
                eq_name: eq_name.clone(),
                motive: motive.as_ref().map(|m| Motive { name: m.name.clone(), body: g(&m.body) }),
                arms: arms
                    .iter()
                    .map(|a| Arm {
                        ctor: a.ctor.clone(),
                        binders: a.binders.clone(),
                        mults: a.mults.clone(),
                        body: g(&a.body),
                        span: a.span,
                    })
                    .collect(),
                borrow: *borrow,
                span: *span,
            },
            other => other.clone(),
        })
    }
    let _ = &mut tg;
    go(t, from, to)
}

fn fuzz(seed_base: u64, iters: u64, secs: u64) {
    let cur = Arc::new(AtomicU64::new(0));
    let cur2 = cur.clone();
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        // One big-stack thread for the whole run: without it every kernel call below spawns
        // its own, which dominates the run time on a loaded machine.
        watchdog(secs, move || {
            vow_kernel::with_big_stack(move || {
                std::panic::set_hook(Box::new(|_| {}));
                let mut found: Vec<String> = Vec::new();
                for i in 0..iters {
                    let seed = seed_base.wrapping_mul(1_000_003).wrapping_add(i).wrapping_add(1);
                    cur2.store(seed, Ordering::SeqCst);
                    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
                    let (mut env, seeds) = fuzz_prelude();
                    let base = &seeds[r.below(seeds.len() as u64) as usize];
                    let d = mutate_decl(&mut r, base, "fz");
                    let out = catch_unwind(AssertUnwindSafe(|| {
                        let ok = env.check_decl(&d).is_ok();
                        let t = rand_term(&mut r, 4);
                        let _ = env.normalize(&t);
                        if ok {
                            let call = Rc::new(Term::App {
                                fun: Rc::new(Term::Global { name: "fz".into(), span: sp() }),
                                arg: rand_term(&mut r, 2),
                                span: sp(),
                            });
                            let _ = env.normalize(&call);
                        }
                    }));
                    if out.is_err() {
                        found.push(format!("seed {seed}: panic on {d:#?}"));
                        if found.len() > 2 {
                            break;
                        }
                    }
                }
                found
            })
        })
    }));
    match res {
        Ok(found) => assert!(found.is_empty(), "{}", found.join("\n\n")),
        Err(_) => panic!("fuzz hang/overflow at seed {}", cur.load(Ordering::SeqCst)),
    }
}

/// The kernel cannot hang: evaluation and conversion have a deterministic step budget per
/// declaration (`E2038`). The watchdog is only a sanity limit, generous enough for a debug
/// build on a heavily loaded machine (most of the time goes to re-checking the prelude).
#[test]
fn fuzz_no_panic_no_hang() {
    fuzz(1, 800, 600);
    fuzz(2, 800, 600);
}
