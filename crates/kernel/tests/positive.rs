//! Programs the kernel must accept, and the shape of what it returns.

mod common;

use std::rc::Rc;

use common::*;
use vow_core::{Arm, Decl, Motive, Span, Term, TermRef};
use vow_kernel::{decl_hash, deps, pretty, Env};

fn show(env: &Env, n: N) -> String {
    pretty(&env.normalize(&n.closed()), &[])
}

#[test]
fn nat_and_structural_add() {
    let env = prelude();
    assert_eq!(env.rec_arg("add"), Some(0));
    assert_eq!(env.rec_arg("cong"), None);
    let five = env.normalize(&num(5).closed());
    assert_eq!(pretty(&env.normalize(&ap(x("add"), vec![num(2), num(3)]).closed()), &[]), pretty(&five, &[]));
    // `Nat.succ` maps back to the data declaration.
    assert!(matches!(env.decl("Nat.succ"), Some(Decl::Data(d)) if &*d.name == "Nat"));
    assert!(!env.has_errors());
}

#[test]
fn stuck_recursive_call_stays_neutral() {
    let mut env = prelude();
    ok(&mut env, axiom("k", x("Nat")));
    // `add(k, 2)` is stuck on the axiom; `add(2, k)` unfolds twice.
    assert_eq!(show(&env, ap(x("add"), vec![x("k"), num(2)])), "add(k, Nat.succ(Nat.succ(Nat.zero)))");
    assert_eq!(show(&env, ap(x("add"), vec![num(2), x("k")])), "Nat.succ(Nat.succ(k))");
    assert_eq!(env.axioms().iter().map(|a| a.to_string()).collect::<Vec<_>>(), vec!["k".to_string()]);
}

#[test]
fn induction_add_zero() {
    let mut env = prelude();
    let d = func(
        "add_zero",
        vec![p("n", x("Nat"))],
        eq(x("Nat"), ap(x("add"), vec![x("n"), zero()]), x("n")),
        mat(
            x("n"),
            vec![
                arm("zero", &[], refl(x("Nat"), zero())),
                arm(
                    "succ",
                    &["k"],
                    ap(
                        x("cong"),
                        vec![
                            x("Nat"),
                            x("Nat"),
                            x("Nat.succ"),
                            ap(x("add"), vec![x("k"), zero()]),
                            x("k"),
                            ap(x("add_zero"), vec![x("k")]),
                        ],
                    ),
                ),
            ],
        ),
    );
    ok(&mut env, d);
    assert_eq!(env.rec_arg("add_zero"), Some(0));
}

fn sym() -> Decl {
    func(
        "sym",
        vec![p("A", typ()), p("a", x("A")), p("b", x("A")), p("h", eq(x("A"), x("a"), x("b")))],
        eq(x("A"), x("b"), x("a")),
        elim(
            x("A"),
            x("a"),
            x("b"),
            lam("y", x("A"), lam("_", eq(x("A"), x("a"), x("y")), eq(x("A"), x("y"), x("a")))),
            x("h"),
            refl(x("A"), x("a")),
        ),
    )
}

fn trans() -> Decl {
    func(
        "trans",
        vec![
            p("A", typ()),
            p("a", x("A")),
            p("b", x("A")),
            p("c", x("A")),
            p("h1", eq(x("A"), x("a"), x("b"))),
            p("h2", eq(x("A"), x("b"), x("c"))),
        ],
        eq(x("A"), x("a"), x("c")),
        elim(x("A"), x("b"), x("c"), lam("y", x("A"), lam("_", eq(x("A"), x("b"), x("y")), eq(x("A"), x("a"), x("y")))), x("h2"), x("h1")),
    )
}

fn subst() -> Decl {
    func(
        "subst",
        vec![
            p("A", typ()),
            p("P", arr(x("A"), typ())),
            p("a", x("A")),
            p("b", x("A")),
            p("h", eq(x("A"), x("a"), x("b"))),
            p("pa", ap(x("P"), vec![x("a")])),
        ],
        ap(x("P"), vec![x("b")]),
        elim(x("A"), x("a"), x("b"), lam("y", x("A"), lam("_", eq(x("A"), x("a"), x("y")), ap(x("P"), vec![x("y")]))), x("h"), x("pa")),
    )
}

#[test]
fn equality_combinators() {
    let mut env = prelude();
    ok(&mut env, sym());
    ok(&mut env, trans());
    ok(&mut env, subst());
    // They compute on refl.
    let t = ap(x("sym"), vec![x("Nat"), zero(), zero(), refl(x("Nat"), zero())]);
    assert_eq!(show(&env, t), "refl(Nat, Nat.zero)");
}

/// `true` is not `false`: a type-valued match sends `true` to `Unit` and `false` to `Empty`.
pub fn true_ne_false() -> Decl {
    func(
        "true_ne_false",
        vec![p("h", eq(x("Bool"), x("Bool.true"), x("Bool.false")))],
        x("Empty"),
        elim(
            x("Bool"),
            x("Bool.true"),
            x("Bool.false"),
            lam(
                "y",
                x("Bool"),
                lam(
                    "_",
                    eq(x("Bool"), x("Bool.true"), x("y")),
                    mat(x("y"), vec![arm("true", &[], x("Unit")), arm("false", &[], x("Empty"))]).ret("z", typ()),
                ),
            ),
            x("h"),
            x("Unit.unit"),
        ),
    )
}

#[test]
fn true_is_not_false() {
    let mut env = prelude();
    ok(&mut env, true_ne_false());
}

#[test]
fn empty_elimination_with_zero_arms() {
    let mut env = prelude();
    ok(&mut env, func("absurd", vec![p("A", typ()), p("e", x("Empty"))], x("A"), mat(x("e"), vec![])));
    // And with an explicit motive.
    ok(&mut env, func("absurd2", vec![p("A", typ()), p("e", x("Empty"))], x("A"), mat(x("e"), vec![]).ret("_", x("A"))));
}

fn is_tf() -> Decl {
    data(
        "IsTF",
        vec![p("b", x("Bool"))],
        0,
        vec![("yes", vec![gp("p", eq(x("Bool"), x("b"), x("Bool.true")))]), ("no", vec![gp("p", eq(x("Bool"), x("b"), x("Bool.false")))])],
    )
}

fn not() -> Decl {
    func("not", vec![p("b", x("Bool"))], x("Bool"), mat(x("b"), vec![arm("true", &[], x("Bool.false")), arm("false", &[], x("Bool.true"))]))
}

#[test]
fn ghost_proof_field_and_match_with_equation() {
    let mut env = prelude();
    ok(&mut env, is_tf());
    ok(&mut env, not());
    let nb = || ap(x("not"), vec![x("b")]);
    ok(
        &mut env,
        func(
            "decide",
            vec![p("b", x("Bool"))],
            ap(x("IsTF"), vec![nb()]),
            mat(
                nb(),
                vec![arm("true", &[], ap(x("IsTF.yes"), vec![nb(), x("h")])), arm("false", &[], ap(x("IsTF.no"), vec![nb(), x("h")]))],
            )
            .with("h"),
        ),
    );
    // A positive integer: a runtime value with a ghost proof.
    ok(
        &mut env,
        data("Pos", vec![], 0, vec![("mk", vec![p("n", x("i64")), gp("p", eq(x("Bool"), bin("i64.lt", int(0), x("n")), x("Bool.true")))])]),
    );
    ok(&mut env, func("five", vec![], x("Pos"), ap(x("Pos.mk"), vec![int(5), refl(x("Bool"), x("Bool.true"))])));
    ok(&mut env, func("val", vec![p("q", x("Pos"))], x("i64"), mat(x("q"), vec![arm("mk", &["n", "p"], x("n"))])));
    assert_eq!(show(&env, ap(x("val"), vec![x("five")])), "5");
}

fn by_refl(name: &str, lhs: N, rhs: i64) -> Decl {
    func(name, vec![], eq(x("i64"), lhs, int(rhs)), refl(x("i64"), int(rhs)))
}

fn nz() -> N {
    refl(x("Bool"), x("Bool.false"))
}

#[test]
fn i64_computes_by_refl() {
    let mut env = Env::new();
    const MIN: i64 = i64::MIN;
    const MAX: i64 = i64::MAX;
    let cases = vec![
        ("add", bin("i64.add", int(2), int(3)), 5),
        ("sub", bin("i64.sub", int(2), int(3)), -1),
        ("mul", bin("i64.mul", int(-4), int(3)), -12),
        ("wrap_add", bin("i64.add", int(MAX), int(1)), MIN),
        ("wrap_sub", bin("i64.sub", int(MIN), int(1)), MAX),
        ("wrap_mul", bin("i64.mul", int(MIN), int(-1)), MIN),
        ("div", ap(x("i64.div"), vec![int(7), int(2), nz()]), 3),
        ("div_neg", ap(x("i64.div"), vec![int(-7), int(2), nz()]), -3),
        ("div_neg2", ap(x("i64.div"), vec![int(7), int(-2), nz()]), -3),
        ("rem", ap(x("i64.rem"), vec![int(7), int(2), nz()]), 1),
        ("rem_neg", ap(x("i64.rem"), vec![int(-7), int(2), nz()]), -1),
        ("rem_neg2", ap(x("i64.rem"), vec![int(7), int(-2), nz()]), 1),
        ("div_min", ap(x("i64.div"), vec![int(MIN), int(-1), nz()]), MIN),
        ("rem_min", ap(x("i64.rem"), vec![int(MIN), int(-1), nz()]), 0),
        ("and", bin("i64.and", int(-10), int(12)), 4),
        ("or", bin("i64.or", int(-10), int(12)), -2),
        ("xor", bin("i64.xor", int(-10), int(12)), -6),
        ("shl", bin("i64.shl", int(3), int(62)), -4611686018427387904),
        ("shl_sign", bin("i64.shl", int(1), int(63)), MIN),
        // Counts are taken modulo 64: their low six bits.
        ("shl_64", bin("i64.shl", int(3), int(64)), 3),
        ("shl_neg", bin("i64.shl", int(3), int(-1)), MIN),
        ("shl_big", bin("i64.shl", int(3), int((1 << 32) + 1)), 6),
        ("shr_u", bin("i64.shr_u", int(-1), int(60)), 15),
        ("shr_u_0", bin("i64.shr_u", int(-1), int(MIN)), -1),
        ("shr_u_min", bin("i64.shr_u", int(MIN), int(127)), 1),
        ("shr_s", bin("i64.shr_s", int(-5), int(1)), -3),
        ("shr_s_min", bin("i64.shr_s", int(MIN), int(-1)), -1),
        ("ctz", ap(x("i64.ctz"), vec![int(-40)]), 3),
        ("ctz_one", ap(x("i64.ctz"), vec![int(1)]), 0),
        ("ctz_min", ap(x("i64.ctz"), vec![int(MIN)]), 63),
        ("ctz_none", ap(x("i64.ctz"), vec![int(0)]), 64),
    ];
    for (name, lhs, rhs) in cases {
        ok(&mut env, by_refl(name, lhs, rhs));
    }
    let cmp = |name: &str, op: &str, a: i64, c: i64, r: &str| {
        func(name, vec![], eq(x("Bool"), bin(op, int(a), int(c)), x(r)), refl(x("Bool"), x(r)))
    };
    ok(&mut env, cmp("eq1", "i64.eq", 3, 3, "Bool.true"));
    ok(&mut env, cmp("eq2", "i64.eq", 3, 4, "Bool.false"));
    ok(&mut env, cmp("lt1", "i64.lt", MIN, 0, "Bool.true"));
    ok(&mut env, cmp("lt2", "i64.lt", 0, 0, "Bool.false"));
    ok(&mut env, cmp("le1", "i64.le", 0, 0, "Bool.true"));
    ok(&mut env, cmp("le2", "i64.le", 1, -1, "Bool.false"));
    // The exact results at the ends, and the operations that are the same as the wrapping ones.
    for (i, (op, a, c, fits)) in [
        ("add", MAX, 0, true),
        ("add", MAX, 1, false),
        ("add", MIN, -1, false),
        ("sub", MIN, 1, false),
        ("sub", 0, MIN, false),
        ("sub", -1, MIN, true),
        ("mul", MIN, -1, false),
        ("mul", MIN, 1, true),
        ("mul", 1 << 32, 1 << 31, false),
        ("mul", 1 << 32, -(1 << 31), true),
    ]
    .into_iter()
    .enumerate()
    {
        let r = if fits { "Bool.true" } else { "Bool.false" };
        ok(&mut env, cmp(&format!("fits{i}"), &format!("i64.{op}_fits"), a, c, r));
        let wrong = if fits { "Bool.false" } else { "Bool.true" };
        rejects(&mut env, cmp(&format!("not_fits{i}"), &format!("i64.{op}_fits"), a, c, wrong), "E2002");
        let plain = bin(&format!("i64.{op}"), int(a), int(c));
        let same = |name: String, l: N| func(&name, vec![], eq(x("i64"), l, plain.clone()), refl(x("i64"), plain.clone()));
        ok(&mut env, same(format!("stops{i}"), bin(&format!("i64.{op}_or_stop"), int(a), int(c))));
        let exact = same(format!("exact{i}"), ap(x(&format!("i64.{op}_exact")), vec![int(a), int(c), refl(x("Bool"), x("Bool.true"))]));
        if fits {
            ok(&mut env, exact);
        } else {
            rejects(&mut env, exact, "E2002");
        }
    }
    // And wrong results are rejected.
    rejects(&mut env, by_refl("bad", bin("i64.add", int(2), int(2)), 5), "E2002");
    rejects(&mut env, by_refl("bad_and", bin("i64.and", int(-10), int(12)), 5), "E2002");
    rejects(&mut env, by_refl("bad_shift", bin("i64.shr_s", int(-5), int(1)), -2), "E2002");
    rejects(&mut env, by_refl("bad_ctz", ap(x("i64.ctz"), vec![int(0)]), 63), "E2002");
}

#[test]
fn division_with_proof_from_match_equation() {
    let mut env = Env::new();
    ok(
        &mut env,
        func(
            "safe_div",
            vec![p("a", x("i64")), p("n", x("i64"))],
            x("i64"),
            mat(
                bin("i64.eq", x("n"), int(0)),
                vec![arm("true", &[], int(0)), arm("false", &[], ap(x("i64.div"), vec![x("a"), x("n"), x("h")]))],
            )
            .with("h"),
        ),
    );
    assert_eq!(show(&env, ap(x("safe_div"), vec![int(7), int(2)])), "3");
    assert_eq!(show(&env, ap(x("safe_div"), vec![int(7), int(0)])), "0");
    // Without the equation the proof is missing.
    rejects(
        &mut env,
        func(
            "bad_div",
            vec![p("a", x("i64")), p("n", x("i64"))],
            x("i64"),
            mat(
                bin("i64.eq", x("n"), int(0)),
                vec![arm("true", &[], int(0)), arm("false", &[], ap(x("i64.div"), vec![x("a"), x("n"), refl(x("Bool"), x("Bool.false"))]))],
            ),
        ),
        "E2002",
    );
}

#[test]
fn proc_recursing_on_i64() {
    let mut env = Env::new();
    let body = mat(
        bin("i64.le", x("n"), int(0)),
        vec![
            arm("true", &[], int(0)),
            arm(
                "false",
                &[],
                let_(
                    "_",
                    ap(x("io.print_i64"), vec![x("n")]),
                    let_("r", ap(x("countdown"), vec![bin("i64.sub", x("n"), int(1))]), bin("i64.add", x("r"), int(1))),
                ),
            ),
        ],
    );
    ok(&mut env, proc_("countdown", vec![p("n", x("i64"))], x("i64"), body));
    // Tail call and a call in a let value inside a let value chain.
    ok(&mut env, proc_("main", vec![], x("i64"), ap(x("countdown"), vec![int(3)])));
    ok(&mut env, proc_("main2", vec![], x("i64"), let_("a", let_("b", ap(x("countdown"), vec![int(1)]), x("b")), x("a"))));
    assert_eq!(env.rec_arg("countdown"), None);
    // A proc never unfolds.
    assert_eq!(show(&env, ap(x("i64.add"), vec![int(1), int(1)])), "2");
}

#[test]
fn elaboration_fills_annotations() {
    let mut env = prelude();
    let d = func(
        "double",
        vec![p("n", x("Nat"))],
        x("Nat"),
        let_("m", x("n"), mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], succ(succ(ap(x("double"), vec![x("k")]))))])),
    );
    let Decl::Fn(f) = ok(&mut env, d) else { panic!("not a fn") };
    let Term::Let { ty: Some(ty), body, .. } = &*f.body else { panic!("let.ty not filled: {:?}", f.body) };
    assert_eq!(pretty(ty, &[]), "Nat");
    let Term::Match { scrut_ty: Some(st), motive: Some(m), .. } = &**body else { panic!("match not elaborated") };
    assert_eq!(pretty(st, &["n".into(), "m".into()]), "Nat");
    assert_eq!(pretty(&m.body, &["n".into(), "m".into(), "z".into()]), "Nat");
    assert_eq!(env.rec_arg("double"), Some(0));
    assert_eq!(show(&env, ap(x("double"), vec![num(2)])), show(&env, num(4)));
}

#[test]
fn generalised_motive_is_recorded() {
    let mut env = prelude();
    let d = func(
        "refl_n",
        vec![p("n", x("Nat"))],
        eq(x("Nat"), x("n"), x("n")),
        mat(x("n"), vec![arm("zero", &[], refl(x("Nat"), zero())), arm("succ", &["k"], refl(x("Nat"), succ(x("k"))))]),
    );
    let Decl::Fn(f) = ok(&mut env, d) else { panic!() };
    let Term::Match { motive: Some(m), .. } = &*f.body else { panic!() };
    assert_eq!(pretty(&m.body, &["n".into(), "z".into()]), "Eq(Nat, z, z)");
    assert_eq!(
        pretty(&f.body, &["n".into()]),
        "match n as n1 returns Eq(Nat, n1, n1) { zero => refl(Nat, Nat.zero), succ(k) => refl(Nat, Nat.succ(k)) }"
    );
}

#[test]
fn elaborated_declarations_recheck_identically() {
    let mut env = prelude();
    let mut decls = vec![nat(), add(), empty(), cong(), sym(), trans(), subst(), true_ne_false(), is_tf(), not()];
    decls.push(func(
        "add_zero",
        vec![p("n", x("Nat"))],
        eq(x("Nat"), ap(x("add"), vec![x("n"), zero()]), x("n")),
        mat(
            x("n"),
            vec![
                arm("zero", &[], refl(x("Nat"), zero())),
                arm(
                    "succ",
                    &["k"],
                    ap(
                        x("cong"),
                        vec![
                            x("Nat"),
                            x("Nat"),
                            x("Nat.succ"),
                            ap(x("add"), vec![x("k"), zero()]),
                            x("k"),
                            ap(x("add_zero"), vec![x("k")]),
                        ],
                    ),
                ),
            ],
        ),
    ));
    let mut fresh = Env::new();
    let mut env2 = Env::new();
    for d in decls {
        let e1 = match env.check_decl(&d) {
            Ok(e) => e,
            Err(_) => ok(&mut fresh, d.clone()), // already in the prelude
        };
        let e2 = ok(&mut env2, e1.clone());
        let none = |_: &str| None;
        assert_eq!(decl_hash(&e1, &none), decl_hash(&e2, &none), "{} is not stable", e1.name());
    }
}

/// Rewrites every span and binder name, keeping the meaning.
fn scramble(t: &TermRef) -> TermRef {
    let sp = Span::new(7, 1, 99);
    let nm = || "renamed".into();
    let s = scramble;
    Rc::new(match &**t {
        Term::Var { idx, .. } => Term::Var { idx: *idx, span: sp },
        Term::Global { name, .. } => Term::Global { name: name.clone(), span: sp },
        Term::Type { level, .. } => Term::Type { level: *level, span: sp },
        Term::Pi { mult, dom, cod, .. } => Term::Pi { mult: *mult, name: nm(), dom: s(dom), cod: s(cod), span: sp },
        Term::Lam { mult, dom, body, .. } => Term::Lam { mult: *mult, name: nm(), dom: s(dom), body: s(body), span: sp },
        Term::App { fun, arg, .. } => Term::App { fun: s(fun), arg: s(arg), span: sp },
        Term::Let { mult, ty, val, body, .. } => {
            Term::Let { mult: *mult, name: nm(), ty: ty.as_ref().map(s), val: s(val), body: s(body), span: sp, run: Default::default() }
        }
        Term::Int { value, .. } => Term::Int { value: *value, span: sp },
        Term::Eq { ty, lhs, rhs, .. } => Term::Eq { ty: s(ty), lhs: s(lhs), rhs: s(rhs), span: sp },
        Term::Refl { ty, val, .. } => Term::Refl { ty: s(ty), val: s(val), span: sp },
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            Term::EqElim { ty: s(ty), lhs: s(lhs), rhs: s(rhs), motive: s(motive), proof: s(proof), base: s(base), span: sp }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, .. } => Term::Match {
            scrut: s(scrut),
            scrut_ty: scrut_ty.as_ref().map(s),
            eq_name: eq_name.as_ref().map(|_| nm()),
            motive: motive.as_ref().map(|m| Motive { name: nm(), body: s(&m.body) }),
            arms: arms
                .iter()
                .map(|a| Arm {
                    ctor: a.ctor.clone(),
                    binders: a.binders.iter().map(|_| nm()).collect(),
                    mults: a.mults.clone(),
                    body: s(&a.body),
                    span: sp,
                })
                .collect(),
            borrow: *borrow,
            span: sp,
        },
        Term::Field { scrut, field, .. } => Term::Field { scrut: s(scrut), field: field.clone(), span: sp },
        Term::Hole { .. } => Term::Hole { span: sp },
        Term::Own { .. } => Term::Own { span: sp },
        Term::Auto { .. } => Term::Auto { span: sp },
        Term::Str { bytes, .. } => Term::Str { bytes: bytes.clone(), span: sp },
        Term::Float { bits, .. } => Term::Float { bits: *bits, span: sp },
        Term::Loop { vars, ret, ends, body, .. } => Term::Loop {
            vars: vars.iter().map(|v| vow_core::LoopVar { mult: v.mult, name: nm(), ty: s(&v.ty), init: s(&v.init), span: sp }).collect(),
            ret: s(ret),
            ends: ends.map(s),
            body: s(body),
            span: sp,
        },
        Term::Continue { args, .. } => Term::Continue { args: args.iter().map(s).collect(), span: sp },
        Term::Break { value, .. } => Term::Break { value: s(value), span: sp },
        Term::LeftOut { .. } => Term::LeftOut { span: sp },
        Term::ByType { form, args: [a, b], .. } => Term::ByType { form: *form, args: [s(a), s(b)], span: sp },
    })
}

#[test]
fn decl_hash_ignores_spans_and_binder_names() {
    let Decl::Fn(f) = add() else { panic!() };
    let mut g = f.clone();
    g.span = Span::new(3, 4, 5);
    g.params =
        f.params.iter().map(|p| vow_core::Param { name: "q".into(), ty: scramble(&p.ty), span: Span::new(1, 1, 1), ..p.clone() }).collect();
    g.ret = scramble(&f.ret);
    g.body = scramble(&f.body);
    let nat_hash = |n: &str| if n == "Nat" { Some([1u8; 32]) } else { None };
    let h1 = decl_hash(&Decl::Fn(f.clone()), &nat_hash);
    let h2 = decl_hash(&Decl::Fn(g), &nat_hash);
    assert_eq!(h1, h2);
    // A dependency's hash matters.
    let other = |n: &str| if n == "Nat" { Some([2u8; 32]) } else { None };
    assert_ne!(h1, decl_hash(&Decl::Fn(f.clone()), &other));
    // So does the content.
    let mut changed = f.clone();
    changed.body = ap(x("Nat.succ"), vec![x("m")]).core(&mut vec!["n".into(), "m".into()]);
    assert_ne!(h1, decl_hash(&Decl::Fn(changed), &nat_hash));
    assert_eq!(deps(&Decl::Fn(f)), vec!["Nat".into(), "Nat.succ".into()] as Vec<vow_core::Name>);
    // The names of fields are no binder names: `x.f` finds one by its name.
    let Decl::Data(mut d) = nat() else { panic!() };
    let before = decl_hash(&Decl::Data(d.clone()), &|_| None);
    d.ctors[1].fields[0].name = "renamed".into();
    assert_ne!(before, decl_hash(&Decl::Data(d), &|_| None));
    // Data types do not depend on their own constructors.
    assert!(deps(&nat()).is_empty());
}

#[test]
fn holes_report_goal_and_context_and_checking_continues() {
    let mut env = prelude();
    let d = func("f", vec![p("n", x("Nat")), gp("m", x("Nat"))], x("Nat"), ap(x("add"), vec![hole(), succ(hole())]));
    let ds = errs(&mut env, d);
    assert_eq!(codes(&ds), vec!["E2001", "E2001"]);
    for d in &ds {
        assert_eq!(d.notes, vec!["goal: Nat".to_string(), "n: Nat".to_string(), "ghost m: Nat".to_string()]);
    }
    // A hole under a match arm sees the arm's binders and the equation.
    let d = func(
        "g",
        vec![p("n", x("Nat"))],
        eq(x("Nat"), x("n"), x("n")),
        mat(x("n"), vec![arm("zero", &[], hole()), arm("succ", &["n"], hole())]).with("h"),
    );
    let ds = errs(&mut env, d);
    assert_eq!(codes(&ds), vec!["E2001", "E2001"]);
    assert_eq!(ds[1].notes[0], "goal: Eq(Nat, Nat.succ(n1), Nat.succ(n1))");
    assert_eq!(ds[1].notes[2], "n1: Nat");
    assert_eq!(ds[1].notes[3], "ghost h: Eq(Nat, n, Nat.succ(n1))");
}

#[test]
fn error_recovery_registers_signature() {
    let mut env = prelude();
    rejects(&mut env, func("broken", vec![p("n", x("Nat"))], x("Nat"), x("Bool.true")), "E2002");
    assert!(env.has_errors());
    // Its rejected body is never exposed.
    assert!(env.decl("broken").is_none());
    assert!(!env.is_checked("broken"));
    assert!(env.is_checked("add") && env.is_checked("Bool") && env.is_checked("i64.add"));
    // Later declarations still see `broken`, which never unfolds.
    ok(&mut env, func("user", vec![], x("Nat"), ap(x("broken"), vec![zero()])));
    assert_eq!(show(&env, x("user")), "broken(Nat.zero)");
    // A failing signature registers nothing.
    rejects(&mut env, func("badsig", vec![p("n", x("Nope"))], x("Nat"), zero()), "E2004");
    rejects(&mut env, func("user2", vec![], x("Nat"), x("badsig")), "E2004");
    // A data type whose constructors fail is registered but opaque.
    rejects(&mut env, data("D", vec![], 0, vec![("mk", vec![p("x", x("Nope"))])]), "E2004");
    assert!(env.decl("D").is_none());
    // A failed data type leaves no constructors behind.
    rejects(&mut env, func("mkD", vec![], x("D"), x("D.mk")), "E2004");
    rejects(&mut env, data("Neg", vec![], 0, vec![("mk", vec![p("f", arr(x("Neg"), x("Empty")))])]), "E2010");
    assert!(env.decl("Neg").is_none() && env.decl("Neg.mk").is_none());
    rejects(&mut env, func("loopy", vec![p("n", x("Nat"))], x("Empty"), ap(x("loopy"), vec![x("n")])), "E2011");
    assert!(env.decl("loopy").is_none() && env.rec_arg("loopy").is_none());
    ok(&mut env, func("useD", vec![p("d", x("D"))], x("D"), x("d")));
    rejects(&mut env, func("matchD", vec![p("d", x("D"))], x("Nat"), mat(x("d"), vec![])), "E2016");
}

#[test]
fn pretty_printing() {
    let names: Vec<vow_core::Name> = vec!["x".into()];
    let t = pi("x", x("Nat"), eq(x("Nat"), x("x"), x("x"))).core(&mut vec!["x".into()]);
    assert_eq!(pretty(&t, &names), "(x1: Nat) -> Eq(Nat, x1, x1)");
    assert_eq!(pretty(&arr(arr(x("Nat"), x("Nat")), x("Nat")).closed(), &[]), "(Nat -> Nat) -> Nat");
    assert_eq!(pretty(&gpi("p", x("Nat"), x("Nat")).closed(), &[]), "(ghost p: Nat) -> Nat");
    let ops = bin("i64.add", int(1), bin("i64.mul", int(2), int(-3)));
    assert_eq!(pretty(&ops.closed(), &[]), "1 + 2 * -3");
    let l = lam("x", x("Nat"), lam("x", x("Nat"), idx(1)));
    assert_eq!(pretty(&l.closed(), &[]), "fn(x: Nat) => fn(x1: Nat) => x");
    let b = let_("a", int(1), glet("b", x("a"), x("b")));
    assert_eq!(pretty(&b.closed(), &[]), "{ let a = 1; ghost let b = a; b }");
    assert_eq!(pretty(&x("Bool.true").closed(), &[]), "true");
    assert_eq!(pretty(&ty(2).closed(), &[]), "Type(2)");
    assert_eq!(pretty(&idx(4).closed(), &[]), "#4");
    // `==` whose types are not known yet binds like the one between numbers.
    let same = Rc::new(Term::ByType { form: vow_core::Form::Equal, args: [int(1).closed(), int(2).closed()], span: Span::NONE });
    let sum = Rc::new(Term::ByType { form: vow_core::Form::Equal, args: [same.clone(), same.clone()], span: Span::NONE });
    assert_eq!((pretty(&same, &[]).as_str(), pretty(&sum, &[]).as_str()), ("1 == 2", "(1 == 2) == (1 == 2)"));
}

#[test]
fn moderate_depth_computation() {
    let mut env = prelude();
    // add(500, 500) == 1000 by refl: 500 unfoldings and a 1000-deep value.
    let d = func("big", vec![], eq(x("Nat"), ap(x("add"), vec![num(500), num(500)]), num(1000)), refl(x("Nat"), num(1000)));
    ok(&mut env, d);
}
