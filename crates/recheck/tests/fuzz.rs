//! Test 3: differential fuzzing of the rechecker against the kernel.
//!
//! Elaborated declarations of the real programs are mutated (deterministic seeds) and
//! each mutant is given to both checkers, in an environment holding exactly the
//! declarations before it. Every disagreement is classified:
//!
//! - `kernel-recomputes`: the kernel accepts, the rechecker rejects, and the rechecker
//!   accepts the kernel's re-elaboration of the mutant. The mutation corrupted an
//!   annotation (a binder or arm multiplicity, a recorded scrutinee type) that the kernel,
//!   being an elaborator, recomputes and the rechecker, being a checker, verifies. This
//!   is the documented, justified difference.
//! - `kernel-proves`: the mutation put an `auto` where the kernel searches for a proof (LANGUAGE.md
//!   8.3). The rechecker does not search, so it rejects the `auto` itself, and accepts the
//!   proof that the kernel wrote in its place.
//! - `kernel-other-proof`: the mutation left a proof of the right equation, but for the proofs in its calls. The kernel writes
//!   `{ ghost let _ = proof; auto }` there (LANGUAGE.md 5.4), and the rechecker accepts that. Nothing else may differ.
//! - `ownership-only`: the kernel rejects only with ownership errors (E25xx, 7.2), which
//!   the rechecker does not re-check by design.
//! - `kernel-accepts-only` (unexplained) and `rechecker-accepts-only`: real
//!   disagreements, listed with samples for investigation.
//!
//! `cargo test` runs a short deterministic campaign; the long one (100,000 mutants) is
//! `#[ignore]`d: `cargo test -p vow-recheck --test fuzz -- --ignored --nocapture`.

mod common;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use common::terms::*;
use common::*;
use vow_core::builtins::REFINED;
use vow_core::{Decl, FnDecl, FnKind, Mult, Name, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next() % n as u64) as usize
        }
    }
    fn pick<'a, T>(&mut self, v: &'a [T]) -> Option<&'a T> {
        if v.is_empty() {
            None
        } else {
            v.get(self.below(v.len()))
        }
    }
}

/// Names of one program grouped by kind, and a pool of its subterms.
struct Pools {
    groups: Vec<Vec<Name>>,
    group_of: HashMap<Name, usize>,
    subterms: Vec<TermRef>,
}

fn decl_group(d: &Decl) -> Vec<(Name, usize)> {
    match d {
        Decl::Data(x) => {
            let mut v = vec![(x.name.clone(), 0)];
            v.extend(x.ctors.iter().map(|c| (Name::from(format!("{}.{}", x.name, c.name)), 1)));
            v
        }
        Decl::Fn(f) if f.kind == FnKind::Total => vec![(f.name.clone(), 2)],
        Decl::Fn(f) => vec![(f.name.clone(), 3)],
        Decl::Rec(_) => d.names().map(|n| (n.clone(), 3)).collect(),
        Decl::Extern(e) if e.kind == vow_core::FnKind::Total => vec![(e.name.clone(), 2)],
        Decl::Extern(e) => vec![(e.name.clone(), 3)],
        Decl::Axiom(a) => vec![(a.name.clone(), 4)],
        Decl::TypeConst(c) => vec![(c.name.clone(), 0)],
    }
}

fn pools(decls: &[Decl]) -> Pools {
    let mut groups = vec![Vec::new(); 6];
    let mut group_of = HashMap::new();
    let builtins: [(&str, usize); 30] = [
        ("Bool", 0),
        ("Unit", 0),
        ("Bool.true", 1),
        ("Bool.false", 1),
        ("Unit.unit", 1),
        ("io.print_i64", 3),
        ("i64", 4),
        ("i64.add", 5),
        ("i64.sub", 5),
        ("i64.mul", 5),
        ("i64.and", 5),
        ("i64.or", 5),
        ("i64.xor", 5),
        ("i64.shl", 5),
        ("i64.shr_u", 5),
        ("i64.shr_s", 5),
        ("i64.eq", 5),
        ("i64.lt", 5),
        ("i64.le", 5),
        ("i64.div", 2),
        ("i64.ctz", 2),
        ("i64.add_fits", 5),
        ("i64.sub_fits", 5),
        ("i64.mul_fits", 5),
        ("i64.add_exact", 2),
        ("i64.sub_exact", 2),
        ("i64.mul_exact", 2),
        ("i64.add_or_stop", 5),
        ("i64.sub_or_stop", 5),
        ("i64.mul_or_stop", 5),
    ];
    for (n, g) in builtins {
        groups[g].push(Name::from(n));
        group_of.insert(Name::from(n), g);
    }
    let mut subterms = Vec::new();
    for d in decls {
        for (n, g) in decl_group(d) {
            groups[g].push(n.clone());
            group_of.insert(n, g);
        }
        map_terms(d, &mut |t| {
            collect(t, &mut subterms);
            t.clone()
        });
    }
    Pools { groups, group_of, subterms }
}

fn collect(t: &TermRef, out: &mut Vec<TermRef>) {
    if out.len() > 20_000 {
        return;
    }
    out.push(t.clone());
    for c in children(t) {
        collect(&c, out);
    }
}

/// Renames a declaration (and its own recursive references) to `new`; of a group the members
/// after the first to `new` and a number.
fn rename(d: &Decl, new: &str) -> Decl {
    let news = |i: usize| -> Name {
        if i == 0 {
            new.into()
        } else {
            format!("{new}.{i}").into()
        }
    };
    let olds: Vec<Name> = d.names().cloned().collect();
    let mut fix = |t: &TermRef| {
        rewrite(t, &mut |n| match &**n {
            Term::Global { name, span } => {
                let i = olds.iter().position(|old| old == name)?;
                Some(Rc::new(Term::Global { name: news(i), span: *span }))
            }
            _ => None,
        })
    };
    let d = map_terms(d, &mut fix);
    match d {
        Decl::Data(x) => Decl::Data(vow_core::DataDecl { name: new.into(), ..x }),
        Decl::Fn(x) => Decl::Fn(vow_core::FnDecl { name: new.into(), ..x }),
        Decl::Rec(mut x) => {
            x.first.name = news(0);
            x.rest.iter_mut().enumerate().for_each(|(i, f)| f.name = news(i + 1));
            Decl::Rec(x)
        }
        Decl::Axiom(x) => Decl::Axiom(vow_core::AxiomDecl { name: new.into(), ..x }),
        Decl::Extern(x) => Decl::Extern(vow_core::ExternDecl { name: new.into(), ..x }),
        Decl::TypeConst(x) => Decl::TypeConst(vow_core::TypeConstDecl { name: new.into(), ..x }),
    }
}

const OPS: &[&str] = &[
    "replace-subterm",
    "change-int",
    "swap-args",
    "change-global",
    "alter-motive",
    "change-mult",
    "drop-or-dup-arm",
    "perturb-measure",
    "proof-to-auto",
    "change-var",
];

/// Applies `op` to one random node of the declaration's terms satisfying `want`, with
/// `f` computing the replacement. Returns `None` when no node qualifies.
fn at_random_node(
    rng: &mut Rng,
    d: &Decl,
    want: &dyn Fn(&Term) -> bool,
    f: &mut dyn FnMut(&mut Rng, &TermRef) -> Option<TermRef>,
) -> Option<Decl> {
    // Count qualifying nodes per term slot.
    let mut counts = Vec::new();
    map_terms(d, &mut |t| {
        let mut n = 0;
        rewrite(t, &mut |x| {
            if want(x) {
                n += 1;
            }
            None
        });
        counts.push(n);
        t.clone()
    });
    let total: usize = counts.iter().sum();
    if total == 0 {
        return None;
    }
    let mut k = rng.below(total);
    let (mut slot, mut idx) = (0, 0);
    for (i, c) in counts.iter().enumerate() {
        if k < *c {
            slot = i;
            idx = k;
            break;
        }
        k -= c;
    }
    let mut cur = 0;
    let mut changed = false;
    let out = map_terms(d, &mut |t| {
        let i = cur;
        cur += 1;
        if i != slot {
            return t.clone();
        }
        let mut seen = 0;
        rewrite(t, &mut |x| {
            if changed || !want(x) {
                return None;
            }
            if seen == idx {
                seen += 1;
                let r = f(rng, x);
                changed = r.is_some();
                return r;
            }
            seen += 1;
            None
        })
    });
    changed.then_some(out)
}

fn other_mult(rng: &mut Rng, m: Mult) -> Mult {
    let all = [Mult::Ghost, Mult::Many, Mult::Linear, Mult::Ref];
    let opts: Vec<Mult> = all.into_iter().filter(|x| *x != m).collect();
    opts[rng.below(opts.len())]
}

fn mutate(rng: &mut Rng, d: &Decl, p: &Pools, op: &str) -> Option<Decl> {
    match op {
        "replace-subterm" => {
            let pool = &p.subterms;
            at_random_node(rng, d, &|_| true, &mut |r, _| r.pick(pool).cloned())
        }
        "change-int" => at_random_node(rng, d, &|t| matches!(t, Term::Int { .. }), &mut |r, t| {
            let Term::Int { value, span } = &**t else { return None };
            let choices = [value.wrapping_add(1), value.wrapping_sub(1), 0, 1, -1, i64::MAX, i64::MIN, value.wrapping_neg()];
            let v = choices[r.below(choices.len())];
            (v != *value).then(|| mk(Term::Int { value: v, span: *span }))
        }),
        "swap-args" => {
            at_random_node(rng, d, &|t| matches!(t, Term::App { fun, .. } if matches!(&**fun, Term::App { .. })), &mut |_, t| {
                let Term::App { fun, arg: b, span } = &**t else { return None };
                let Term::App { fun: f, arg: a, span: s2 } = &**fun else { return None };
                Some(mk(Term::App { fun: mk(Term::App { fun: f.clone(), arg: b.clone(), span: *s2 }), arg: a.clone(), span: *span }))
            })
        }
        "change-global" => at_random_node(rng, d, &|t| matches!(t, Term::Global { .. }), &mut |r, t| {
            let Term::Global { name, span } = &**t else { return None };
            let g = *p.group_of.get(name)?;
            let other = r.pick(&p.groups[g])?.clone();
            (other != *name).then(|| mk(Term::Global { name: other, span: *span }))
        }),
        // The function of an instance for that of another type or for another member.
        "other-member" => {
            at_random_node(rng, d, &|t| matches!(t, Term::Global { name, .. } if name.matches('.').count() > 1), &mut |r, t| {
                let Term::Global { name, span } = &**t else { return None };
                let alike: Vec<&Name> = p.groups[2].iter().filter(|n| n.matches('.').count() > 1 && *n != name).collect();
                let other = (*r.pick(&alike)?).clone();
                Some(mk(Term::Global { name: other, span: *span }))
            })
        }
        "other-law" => at_random_node(rng, d, &|t| matches!(t, Term::Field { .. }), &mut |r, t| {
            let Term::Field { scrut, field, span } = &**t else { return None };
            if r.below(2) == 0 {
                let Term::App { fun, .. } = &**scrut else { return None };
                return Some(mk(Term::Field { scrut: fun.clone(), field: field.clone(), span: *span }));
            }
            let fields: Vec<&Name> =
                p.subterms.iter().filter_map(|t| if let Term::Field { field, .. } = &**t { Some(field) } else { None }).collect();
            Some(mk(Term::Field { scrut: scrut.clone(), field: (*r.pick(&fields)?).clone(), span: *span }))
        }),
        "alter-motive" => {
            let pool = &p.subterms;
            at_random_node(rng, d, &|t| matches!(t, Term::Match { motive: Some(_), .. }), &mut |r, t| {
                let mut t2 = (**t).clone();
                if let Term::Match { motive: Some(m), .. } = &mut t2 {
                    m.body = match r.below(3) {
                        0 => gl("Bool"),
                        1 => gl("i64"),
                        _ => r.pick(pool)?.clone(),
                    };
                }
                Some(Rc::new(t2))
            })
        }
        "change-mult" => {
            // Either a parameter or field, or a binder inside a term.
            if rng.below(2) == 0 {
                let mut d2 = d.clone();
                let ps: Vec<&mut vow_core::Param> = match &mut d2 {
                    Decl::Data(x) => x.params.iter_mut().chain(x.ctors.iter_mut().flat_map(|c| c.fields.iter_mut())).collect(),
                    Decl::Fn(x) => x.params.iter_mut().collect(),
                    Decl::Rec(x) => std::iter::once(&mut x.first).chain(&mut x.rest).flat_map(|f| f.params.iter_mut()).collect(),
                    Decl::Extern(x) => x.params.iter_mut().collect(),
                    Decl::TypeConst(x) => x.params.iter_mut().collect(),
                    Decl::Axiom(_) => Vec::new(),
                };
                let n = ps.len();
                if n == 0 {
                    return None;
                }
                let i = rng.below(n);
                for (j, prm) in ps.into_iter().enumerate() {
                    if j == i {
                        prm.mult = other_mult(rng, prm.mult);
                    }
                }
                return Some(d2);
            }
            at_random_node(
                rng,
                d,
                &|t| matches!(t, Term::Pi { .. } | Term::Lam { .. } | Term::Let { .. } | Term::Match { .. } | Term::Loop { .. }),
                &mut |r, t| {
                    let mut t2 = (**t).clone();
                    match &mut t2 {
                        Term::Pi { mult, .. } | Term::Lam { mult, .. } | Term::Let { mult, .. } => *mult = other_mult(r, *mult),
                        Term::Match { arms, .. } => {
                            let a = r.below(arms.len());
                            let arm = arms.get_mut(a)?;
                            if arm.mults.is_empty() {
                                return None;
                            }
                            let k = r.below(arm.mults.len());
                            arm.mults[k] = other_mult(r, arm.mults[k]);
                        }
                        Term::Loop { vars, .. } => {
                            let k = r.below(vars.len());
                            let v = vars.get_mut(k)?;
                            v.mult = other_mult(r, v.mult);
                        }
                        _ => return None,
                    }
                    Some(Rc::new(t2))
                },
            )
        }
        "drop-or-dup-arm" => at_random_node(rng, d, &|t| matches!(t, Term::Match { arms, .. } if !arms.is_empty()), &mut |r, t| {
            let mut t2 = (**t).clone();
            if let Term::Match { arms, .. } = &mut t2 {
                let i = r.below(arms.len());
                if r.below(2) == 0 {
                    arms.remove(i);
                } else {
                    let a = arms[i].clone();
                    arms.push(a);
                }
            }
            Some(Rc::new(t2))
        }),
        "perturb-measure" => {
            let Decl::Fn(f) = d else { return None };
            let m = f.decreases.clone()?;
            let n = f.params.len() as u32;
            let new = match rng.below(5) {
                0 => app(gl("i64.add"), &[m, int(1)]),
                1 => app(gl("i64.sub"), &[m, int(1)]),
                2 => int(0),
                3 if n > 0 => var(rng.below(n as usize) as u32),
                _ => app(gl("i64.mul"), &[m, int(2)]),
            };
            Some(Decl::Fn(vow_core::FnDecl { decreases: Some(new), ..f.clone() }))
        }
        "proof-to-auto" => at_random_node(
            rng,
            d,
            &|t| matches!(t, Term::Refl { .. } | Term::EqElim { .. } | Term::App { .. } | Term::Var { .. }),
            &mut |_, _| Some(mk(Term::Auto { span: Span::NONE })),
        ),
        "change-var" => at_random_node(rng, d, &|t| matches!(t, Term::Var { .. }), &mut |r, t| {
            let Term::Var { idx, span } = &**t else { return None };
            let new = if r.below(2) == 0 { idx.saturating_add(1) } else { idx.wrapping_sub(1) };
            (new != *idx && new != u32::MAX).then(|| mk(Term::Var { idx: new, span: *span }))
        }),
        _ => None,
    }
}

/// Whether two terms are equal except for what the kernel recomputes: binder and arm
/// multiplicities, the recorded scrutinee type, and `auto`, elaborated to `refl` or to
/// itself behind the facts of the laws it used, `let ghost _ : fact = law ..; auto` (8.1).
/// The rechecker solves without looking for laws, so it can miss the first `auto`; it must
/// accept the second one, which `campaign` asks it. The kernel also writes the steps between a
/// refinement type and what it refines: `x.self` for `x`, and `T.of(x, proof)`.
fn same_term(a: &TermRef, b: &TermRef) -> bool {
    same_shape(a, b) || converted(b).is_some_and(|x| same_term(a, x))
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

fn same_shape(a: &TermRef, b: &TermRef) -> bool {
    match (&**a, &**b) {
        // The kernel writes the members that a law rests on itself.
        (Term::Field { scrut: x, field: f, .. }, Term::Field { scrut: y, field: g, .. }) if f == g && f.contains('.') => {
            let (x, y) = (without_members(x), without_members(y));
            x.is_some() == y.is_some() && x.zip(y).is_none_or(|(x, y)| same_term(x, y))
        }
        (Term::Auto { .. }, Term::Refl { .. }) => true,
        (Term::Auto { .. }, Term::Let { mult: Mult::Ghost, body, .. }) => same_term(a, body),
        (
            Term::Match { scrut: s1, eq_name: q1, motive: m1, arms: a1, .. },
            Term::Match { scrut: s2, eq_name: q2, motive: m2, arms: a2, .. },
        ) => {
            same_term(s1, s2)
                && q1.is_some() == q2.is_some()
                && match (m1, m2) {
                    (Some(x), Some(y)) => same_term(&x.body, &y.body),
                    (None, None) => true,
                    _ => false,
                }
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| x.ctor == y.ctor && x.binders.len() == y.binders.len() && same_term(&x.body, &y.body))
        }
        (Term::Pi { .. }, Term::Pi { .. }) | (Term::Lam { .. }, Term::Lam { .. }) | (Term::Let { .. }, Term::Let { .. }) => {
            let (ca, cb) = (children(a), children(b));
            ca.len() == cb.len() && ca.iter().zip(&cb).all(|(x, y)| same_term(x, y))
        }
        (Term::Loop { vars: v1, .. }, Term::Loop { vars: v2, .. }) => {
            let (ca, cb) = (children(a), children(b));
            v1.len() == v2.len() && ca.len() == cb.len() && ca.iter().zip(&cb).all(|(x, y)| same_term(x, y))
        }
        _ => {
            let (ca, cb) = (children(a), children(b));
            std::mem::discriminant(&**a) == std::mem::discriminant(&**b)
                && ca.len() == cb.len()
                && leaf_eq(a, b)
                && ca.iter().zip(&cb).all(|(x, y)| same_term(x, y))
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
    ta.len() == tb.len() && ta.iter().zip(&tb).all(|(x, y)| same_term(x, y))
}

/// `d` with `t` for each `{ ghost let _ = t; auto }`.
fn without_other_proofs(d: &Decl) -> Decl {
    fn out(t: &TermRef) -> Option<TermRef> {
        let Term::Let { mult: Mult::Ghost, name, val, body, .. } = &**t else { return None };
        (&**name == "_" && matches!(**body, Term::Auto { .. })).then(|| rewrite(val, &mut out))
    }
    map_terms(d, &mut |t| rewrite(t, &mut out))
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
                        (Ok(_), Ok(())) => rep.both_accept += 1,
                        (Err(_), Err(_)) => rep.both_reject += 1,
                        (Ok(elab), Err(_)) => {
                            // Justified only when the kernel changed nothing but annotations
                            // and the rechecker accepts the kernel's version. It keeps that by
                            // the same name, which the kernel may use in a later proof.
                            let class = if same_modulo_annotations(&m, elab) && rc.add(elab).is_ok() {
                                "kernel-recomputes"
                            } else if op == "proof-to-auto" && ["E2630", "E2631"].contains(&&*codes(&mine)) && rc.add(elab).is_ok() {
                                "kernel-proves"
                            } else if codes(&mine) == "E2602"
                                && same_modulo_annotations(&without_other_proofs(&m), &without_other_proofs(elab))
                                && rc.add(elab).is_ok()
                            {
                                "kernel-other-proof"
                            } else {
                                "kernel-accepts-only"
                            };
                            rep.note(format!("{class} [{op}] rechecker:{}", codes(&mine)), format!("{} {:?}", sample(), mine));
                        }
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

/// Unexplained disagreements: everything except the kernel recomputing an annotation or writing a proof, and `Type` for `Own`.
fn unexplained(rep: &Report) -> Vec<String> {
    let known = ["kernel-recomputes", "kernel-proves", "kernel-other-proof", "ownership-only", "type-for-own"];
    rep.classes.keys().filter(|c| !known.iter().any(|k| c.starts_with(k))).cloned().collect()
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
