//! Registering an already-elaborated declaration without checking it: the kernel side of
//! the proof cache (`vow-cache`).
//!
//! **This is a trusted operation.** [`Env::assume_decl`] believes that its argument is
//! exactly what [`Env::check_decl`] returned for some declaration, in an environment where
//! every global it mentions had the same meaning as now. It does not type-check anything.
//! What it does check is cheap and catches accidents, not forgeries:
//!
//! - the name (and, for a data type, every constructor name) is not taken;
//! - every global the declaration mentions is a declaration (or builtin) that checked
//!   completely, and the declaration mentions itself only where `check_decl` allows it
//!   (a data type in its constructors' fields, a `fn` or `proc` in its own body, a member
//!   of a group in every body of the group);
//! - the terms are no deeper than `check_decl` accepts, contain no hole and no short form
//!   but that of a law of an instance, and have every annotation the checker fills in (`Let.ty`, `Match.scrut_ty`, `Match.motive`);
//! - a data type's (or builtin type's) universe level is in range, an imported function
//!   is a proc, and a `decreases` measure is on a `fn` whose lemma name is free;
//! - a recursive `fn` has a structurally decreasing parameter, recomputed with the
//!   kernel's own structural check (needed anyway, because unfolding depends on it);
//! - every member of a group is a proc without a measure, or every one is a `fn` with one.
//!   A `fn` with a `decreases` measure is not re-checked (the solver's verdict is
//!   believed); it never unfolds and its `f.unfold` lemma is declared again.
//!
//! On success the environment is left exactly as a successful `check_decl` of the
//! original declaration would have left it: same types, kinds, unfolding behaviour,
//! constructors, `rec_arg`, axiom list and `decl` result.

use std::collections::BTreeSet;
use std::rc::Rc;

use vow_core::{Decl, Diag, FnDecl, FnKind, Link, Name, Sort, Span, Term};

use crate::codes::*;
use crate::globals::{former, Global, Globals, Kind};
use crate::instances::{is_recorded, whole_short_law};
use crate::term_util::{app, collect_globals, global, pis, var, walk};
use crate::value::Ev;
use crate::{group_member, hash, redeclared, sort_term, stack, structural, unfold_lemma, unfold_name, Env};

fn refuse(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
    Diag::new(code, span, msg)
}

/// The value of the closed type `t`, refused when evaluating it exceeds the budget of
/// one declaration (the check that produced it fit in that budget, so this only happens
/// to input the kernel did not produce).
fn eval_type(env: &Env, span: Span, t: &Term) -> Result<crate::value::V, Diag> {
    let ev = Ev::new(&env.globals);
    let v = ev.eval(&[], t);
    if ev.budget.spent() {
        return Err(refuse(E_GAVE_UP, span, "gave up evaluating a type"));
    }
    Ok(v)
}

/// Global names mentioned in `terms`.
fn mentioned<'a>(terms: impl IntoIterator<Item = &'a Term>) -> BTreeSet<Name> {
    let mut set = BTreeSet::new();
    for t in terms {
        collect_globals(t, &mut set);
    }
    set
}

/// A node in the terms of `decl` that `check_decl` never produces. The one field access and the one argument left out that
/// it does produce are those of a law in short, of a member that is recorded as one (instances.rs).
pub(crate) fn unelaborated(g: &Globals, decl: &Decl) -> Option<&'static str> {
    let is_own = |name: &str, member: &str| {
        let own = decl.fns().find(|f| *f.name == *name).and_then(|f| f.member.as_ref());
        own.is_some_and(|m| *m.member == *member) || is_recorded(g, name, member)
    };
    hash::decl_terms(decl).into_iter().find_map(|t| unelaborated_in(t, &is_own))
}

fn unelaborated_in(t: &Term, is_member: &dyn Fn(&str, &str) -> bool) -> Option<&'static str> {
    let mut found = None;
    // Every law in short has one argument that is left out. All others are too many.
    let (mut laws, mut left_out) = (0u64, 0u64);
    walk(t, 0, &mut |n, _| {
        if found.is_some() {
            return;
        }
        found = match n {
            Term::Hole { .. } => Some("a hole"),
            Term::Let { ty: None, .. } => Some("a `let` without its type"),
            Term::Match { scrut_ty: None, .. } => Some("a `match` without its scrutinee type"),
            Term::Match { motive: None, .. } => Some("a `match` without its motive"),
            Term::Match { arms, .. } if arms.iter().any(|a| a.mults.len() != a.binders.len()) => {
                Some("a `match` arm without its multiplicities")
            }
            Term::Field { .. } if whole_short_law(n).is_some_and(|(name, member)| is_member(name, member)) => {
                laws += 1;
                None
            }
            Term::Field { .. } => Some("a field access"),
            Term::LeftOut { .. } => {
                left_out += 1;
                None
            }
            Term::ByType { .. } => Some("a call without its function"),
            _ => None,
        };
    });
    found.or((left_out != laws).then_some("an argument that is left out"))
}

/// The globals that `decl` brings, registered in an environment that has `globals` and nothing else. `None` if it is refused.
pub(crate) fn alone(globals: Globals, decl: &Decl) -> Option<Globals> {
    stack::on_big_stack(|| {
        let mut env = Env { globals, ..Env::empty() };
        assume_decl(&mut env, decl).ok()?;
        Some(env.globals)
    })
}

pub(crate) fn assume_decl(env: &mut Env, decl: &Decl) -> Result<(), Diag> {
    let span = decl.span();
    let name = decl.name();
    let terms = hash::decl_terms(decl);
    let deepest = terms.iter().map(|t| stack::nesting(t)).max().unwrap_or(0);
    if deepest > stack::MAX_NESTING {
        let msg = format!("terms nested {deepest} deep; the kernel supports {}", stack::MAX_NESTING);
        return Err(refuse(E_TOO_DEEP, span, msg));
    }
    let mut own = BTreeSet::new();
    for n in decl.names() {
        if env.globals.contains_key(n) || !own.insert(n.clone()) {
            return Err(redeclared(n, span));
        }
    }
    if let Some(what) = unelaborated(&env.globals, decl) {
        return Err(refuse(E_INTERNAL, span, format!("`{name}` is not elaborated: it contains {what}")));
    }
    // Every mentioned global must have checked completely. The declaration itself (and
    // a data type's own constructors) may appear only where `check_decl` registers them
    // before checking that part.
    let (outside, inside): (Vec<&Term>, Vec<&Term>) = match decl {
        Decl::Data(d) => {
            let params = d.params.iter().map(|p| &*p.ty).collect();
            let fields = d.ctors.iter().flat_map(|c| c.fields.iter().map(|f| &*f.ty)).collect();
            (params, fields)
        }
        Decl::Fn(_) | Decl::Rec(_) => {
            let mut signatures: Vec<&Term> = Vec::new();
            for f in decl.fns() {
                signatures.extend(f.params.iter().map(|p| &*p.ty).chain([&*f.ret]).chain(f.decreases.as_deref()));
            }
            (signatures, decl.fns().map(|f| &*f.body).collect())
        }
        Decl::Axiom(a) => (vec![&*a.ty], Vec::new()),
        Decl::Extern(e) => {
            let mut sig: Vec<&Term> = e.params.iter().map(|p| &*p.ty).collect();
            sig.push(&e.ret);
            (sig, Vec::new())
        }
        Decl::TypeConst(c) => (c.params.iter().map(|p| &*p.ty).collect(), Vec::new()),
    };
    let inside_names: BTreeSet<Name> = mentioned(inside).difference(&own).cloned().collect();
    if let Decl::Data(d) = decl {
        own.extend(d.ctors.iter().map(|c| Name::from(format!("{}.{}", d.name, c.name))));
    }
    for g in mentioned(outside).iter().chain(&inside_names) {
        if own.contains(g) {
            return Err(refuse(E_UNKNOWN_GLOBAL, span, format!("`{name}` mentions `{g}` before it is declared")));
        }
        if !env.globals.is_checked(g) {
            return Err(refuse(E_UNKNOWN_GLOBAL, span, format!("`{name}` depends on `{g}`, which is not checked")));
        }
    }
    match decl {
        Decl::Axiom(a) => {
            let ty = eval_type(env, span, &a.ty)?;
            let g = Global { ty, kind: Kind::Axiom, decl: Some(Rc::new(decl.clone())), checked: true };
            env.globals.insert(a.name.clone(), g);
            env.has_axiom(&a.name);
        }
        Decl::Fn(f) => {
            let arity = f.params.len();
            let lemma = f.has_unfold().then(|| unfold_name(&f.name));
            if let Some(l) = lemma.as_ref().filter(|l| env.globals.contains_key(l)) {
                return Err(redeclared(l, span));
            }
            let ty = eval_type(env, span, &pis(&f.params, false, f.ret.clone()))?;
            let kind = match f.kind {
                FnKind::Proc => Kind::Proc { arity, group: None },
                FnKind::Total if lemma.is_some() => Kind::Fn { arity, body: None, rec_arg: None, group: None },
                FnKind::Total => match structural::find_rec_arg(&f.name, arity, &f.body) {
                    Ok(rec_arg) => Kind::Fn { arity, body: Some(f.body.clone()), rec_arg, group: None },
                    Err(()) => {
                        let msg = format!("cannot show that `{}` terminates", f.name);
                        return Err(refuse(E_TERMINATION, span, msg));
                    }
                },
            };
            let rc = Rc::new(decl.clone());
            let g = Global { ty, kind, decl: Some(rc.clone()), checked: true };
            env.globals.insert(f.name.clone(), g);
            if let Some(lemma) = lemma {
                let ty = match eval_type(env, span, &unfold_lemma(f)) {
                    Ok(ty) => ty,
                    Err(e) => {
                        env.globals.remove(&f.name);
                        return Err(e);
                    }
                };
                let g = Global { ty, kind: Kind::Opaque, decl: Some(rc), checked: true };
                env.globals.insert(lemma.clone(), g);
                env.derived.insert(lemma);
            }
        }
        Decl::Rec(r) => {
            let mut lemmas = BTreeSet::new();
            for f in r.members() {
                group_member(r, f)?;
                let lemma = unfold_name(&f.name);
                if f.has_unfold() && (env.globals.contains_key(&lemma) || own.contains(&lemma) || !lemmas.insert(lemma.clone())) {
                    return Err(redeclared(&lemma, span));
                }
            }
            let types = r.members().map(|f| eval_type(env, span, &pis(&f.params, false, f.ret.clone())));
            let group = Rc::new(crate::ends::Group::new(&r.members().collect::<Vec<_>>()));
            for (f, ty) in r.members().zip(types.collect::<Result<Vec<_>, _>>()?) {
                let arity = f.params.len();
                let group = Some(group.clone());
                let kind = match f.kind {
                    FnKind::Proc => Kind::Proc { arity, group },
                    FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None, group },
                };
                let g = Global { ty, kind, decl: Some(Rc::new(Decl::Fn(f.clone()))), checked: true };
                env.globals.insert(f.name.clone(), g);
            }
            let measured: Vec<&FnDecl> = r.members().filter(|f| f.has_unfold()).collect();
            let types: Result<Vec<_>, _> = measured.iter().map(|f| eval_type(env, span, &unfold_lemma(f))).collect();
            let types = types.inspect_err(|_| {
                for f in r.members() {
                    env.globals.remove(&f.name);
                }
            })?;
            for (f, ty) in measured.into_iter().zip(types) {
                let lemma = unfold_name(&f.name);
                let g = Global { ty, kind: Kind::Opaque, decl: Some(Rc::new(Decl::Fn(f.clone()))), checked: true };
                env.globals.insert(lemma.clone(), g);
                env.derived.insert(lemma);
            }
        }
        Decl::Extern(e) => {
            if e.link != Link::Builtin && e.kind != FnKind::Proc {
                return Err(refuse(E_EXTERN_LINK, span, "a function implemented by the host must be a proc"));
            }
            let arity = e.params.len();
            let ty = eval_type(env, span, &pis(&e.params, false, e.ret.clone()))?;
            let kind = match e.kind {
                FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None, group: None },
                FnKind::Proc => Kind::Proc { arity, group: None },
            };
            let g = Global { ty, kind, decl: Some(Rc::new(decl.clone())), checked: true };
            env.globals.insert(e.name.clone(), g);
        }
        Decl::TypeConst(c) => {
            if matches!(c.sort, Sort::Type(l) if crate::check::level_succ(l).is_none()) {
                return Err(refuse(E_UNIVERSE_OVERFLOW, span, "universe level too large"));
            }
            let ty = eval_type(env, span, &pis(&c.params, false, sort_term(c.sort)))?;
            let g = Global { ty, kind: Kind::Opaque, decl: Some(Rc::new(decl.clone())), checked: true };
            env.globals.insert(c.name.clone(), g);
        }
        Decl::Data(d) => {
            for (i, c) in d.ctors.iter().enumerate() {
                let full = format!("{}.{}", d.name, c.name);
                if env.globals.contains_key(full.as_str()) || d.ctors[..i].iter().any(|o| o.name == c.name) {
                    return Err(redeclared(&full, c.span));
                }
            }
            if matches!(d.sort, Sort::Type(l) if crate::check::level_succ(l).is_none()) {
                return Err(refuse(E_UNIVERSE_OVERFLOW, span, "universe level too large"));
            }
            let np = d.params.len();
            let ty = eval_type(env, span, &pis(&d.params, false, sort_term(d.sort)))?;
            // As in `check_data`: the type is registered opaque while the constructor
            // types are evaluated, then completed.
            let g = Global { ty, kind: Kind::Opaque, decl: None, checked: false };
            env.globals.insert(d.name.clone(), g);
            let self_ty = |k: usize| (0..np).fold(global(&d.name), |t, j| app(t, var(u32::try_from(k + np - 1 - j).unwrap_or(u32::MAX))));
            let ctor_tys: Vec<_> = {
                let ev = Ev::new(&env.globals);
                let tys: Vec<_> =
                    d.ctors.iter().map(|c| ev.eval(&[], &pis(&d.params, true, pis(&c.fields, false, self_ty(c.fields.len()))))).collect();
                if ev.budget.spent() {
                    env.globals.remove(&d.name);
                    return Err(refuse(E_GAVE_UP, span, "gave up evaluating the constructor types"));
                }
                tys
            };
            let carried = structural::carried(d, &|n| former(&env.globals, n));
            let rc = Rc::new(decl.clone());
            for (at, (c, ty)) in d.ctors.iter().zip(ctor_tys).enumerate() {
                let kind = Kind::Ctor { data: d.name.clone(), bare: c.name.clone(), at, params: np, fields: c.fields.len() };
                let name: Name = format!("{}.{}", d.name, c.name).into();
                env.globals.insert(name, Global { ty, kind, decl: Some(rc.clone()), checked: true });
            }
            if let Some(g) = env.globals.get_mut(&d.name) {
                g.kind = Kind::Data { params: np, carried };
                g.decl = Some(rc);
                g.checked = true;
            }
        }
    }
    Ok(())
}
