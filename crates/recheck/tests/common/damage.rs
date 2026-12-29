//! Damaging declarations at random, for the comparisons of checkers.
#![allow(dead_code)]

use std::collections::HashMap;
use std::rc::Rc;

use super::terms::*;
use vow_core::{Decl, FnKind, Mult, Name, Span, Term, TermRef};

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next() % n as u64) as usize
        }
    }
    pub fn pick<'a, T>(&mut self, v: &'a [T]) -> Option<&'a T> {
        if v.is_empty() {
            None
        } else {
            v.get(self.below(v.len()))
        }
    }
}

/// Names of one program grouped by kind, and a pool of its subterms.
pub struct Pools {
    pub groups: Vec<Vec<Name>>,
    pub group_of: HashMap<Name, usize>,
    pub subterms: Vec<TermRef>,
}

pub fn decl_group(d: &Decl) -> Vec<(Name, usize)> {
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

pub fn pools(decls: &[Decl]) -> Pools {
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

pub fn collect(t: &TermRef, out: &mut Vec<TermRef>) {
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
pub fn rename(d: &Decl, new: &str) -> Decl {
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

pub const OPS: &[&str] = &[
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
pub fn at_random_node(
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

pub fn other_mult(rng: &mut Rng, m: Mult) -> Mult {
    let all = [Mult::Ghost, Mult::Many, Mult::Linear, Mult::Ref];
    let opts: Vec<Mult> = all.into_iter().filter(|x| *x != m).collect();
    opts[rng.below(opts.len())]
}

pub fn mutate(rng: &mut Rng, d: &Decl, p: &Pools, op: &str) -> Option<Decl> {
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
