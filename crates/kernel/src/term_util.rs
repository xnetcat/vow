//! Small syntactic helpers on core terms: constructors, spines, traversals and
//! de Bruijn index manipulation.

use std::collections::BTreeSet;
use std::rc::Rc;

use vow_core::{Arm, LoopVar, Motive, Mult, Name, Param, Span, Term, TermRef};

pub(crate) fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

pub(crate) fn var(idx: u32) -> TermRef {
    mk(Term::Var { idx, span: Span::NONE })
}

pub(crate) fn global(name: &str) -> TermRef {
    mk(Term::Global { name: name.into(), span: Span::NONE })
}

pub(crate) fn app(fun: TermRef, arg: TermRef) -> TermRef {
    mk(Term::App { fun, arg, span: Span::NONE })
}

pub(crate) fn pi(mult: Mult, name: &str, dom: TermRef, cod: TermRef) -> TermRef {
    mk(Term::Pi { mult, name: name.into(), dom, cod, span: Span::NONE })
}

/// `(p1: T1) -> .. -> (pn: Tn) -> cod`. With `all_ghost`, every binder is ghost.
pub(crate) fn pis(params: &[Param], all_ghost: bool, cod: TermRef) -> TermRef {
    params.iter().rev().fold(cod, |acc, p| {
        let mult = if all_ghost { Mult::Ghost } else { p.mult };
        mk(Term::Pi { mult, name: p.name.clone(), dom: p.ty.clone(), cod: acc, span: Span::NONE })
    })
}

/// Splits `f(a, b)` into `f` and `[(a, span of f(a)), (b, span of f(a, b))]`.
pub(crate) fn spine(t: &Term) -> (&Term, Vec<(&TermRef, Span)>) {
    let mut args = Vec::new();
    let mut cur = t;
    while let Term::App { fun, arg, span } = cur {
        args.push((arg, *span));
        cur = fun;
    }
    args.reverse();
    (cur, args)
}

fn bump(k: u32, n: usize) -> u32 {
    k.saturating_add(u32::try_from(n).unwrap_or(u32::MAX))
}

/// Number of variables an arm body binds.
pub(crate) fn arm_binds(arm: &Arm, has_eq: bool) -> usize {
    arm.binders.len() + usize::from(has_eq)
}

/// Calls `f` on every node of `t`, with the number of binders crossed to reach it.
pub(crate) fn walk(t: &Term, k: u32, f: &mut dyn FnMut(&Term, u32)) {
    f(t, k);
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Loop { vars, ret, ends, body, .. } => {
            for (i, v) in vars.iter().enumerate() {
                walk(&v.ty, bump(k, i), f);
                walk(&v.init, k, f);
            }
            walk(ret, k, f);
            ends.measure().into_iter().for_each(|m| walk(m, bump(k, vars.len()), f));
            walk(body, bump(k, vars.len()), f);
        }
        Term::Continue { args, .. } => {
            for a in args {
                walk(a, k, f);
            }
        }
        Term::Break { value, .. } => walk(value, k, f),
        Term::Field { scrut, .. } => walk(scrut, k, f),
        Term::ByType { args, .. } => args.iter().for_each(|a| walk(a, k, f)),
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            walk(dom, k, f);
            walk(body, bump(k, 1), f);
        }
        Term::App { fun, arg, .. } => {
            walk(fun, k, f);
            walk(arg, k, f);
        }
        Term::Let { ty, val, body, .. } => {
            if let Some(ty) = ty {
                walk(ty, k, f);
            }
            walk(val, k, f);
            walk(body, bump(k, 1), f);
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            walk(ty, k, f);
            walk(lhs, k, f);
            walk(rhs, k, f);
        }
        Term::Refl { ty, val, .. } => {
            walk(ty, k, f);
            walk(val, k, f);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            for x in [ty, lhs, rhs, motive, proof, base] {
                walk(x, k, f);
            }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            walk(scrut, k, f);
            if let Some(st) = scrut_ty {
                walk(st, k, f);
            }
            if let Some(m) = motive {
                walk(&m.body, bump(k, 1), f);
            }
            for a in arms {
                walk(&a.body, bump(k, arm_binds(a, eq_name.is_some())), f);
            }
        }
    }
}

/// Calls `f` on the terms directly inside `t`.
pub(crate) fn for_children<'t>(t: &'t Term, f: &mut dyn FnMut(&'t Term)) {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Loop { vars, ret, ends, body, .. } => {
            for v in vars {
                f(&v.ty);
                f(&v.init);
            }
            f(ret);
            ends.measure().into_iter().for_each(|m| f(m));
            f(body);
        }
        Term::Continue { args, .. } => args.iter().for_each(|a| f(a)),
        Term::Break { value: x, .. } | Term::Field { scrut: x, .. } => f(x),
        Term::ByType { args, .. } => args.iter().for_each(|a| f(a)),
        Term::Pi { dom: a, cod: b, .. }
        | Term::Lam { dom: a, body: b, .. }
        | Term::App { fun: a, arg: b, .. }
        | Term::Refl { ty: a, val: b, .. } => {
            f(a);
            f(b);
        }
        Term::Let { ty, val, body, .. } => {
            ty.iter().for_each(|t| f(t));
            f(val);
            f(body);
        }
        Term::Eq { ty, lhs, rhs, .. } => [ty, lhs, rhs].into_iter().for_each(|x| f(x)),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            [ty, lhs, rhs, motive, proof, base].into_iter().for_each(|x| f(x));
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            f(scrut);
            scrut_ty.iter().for_each(|t| f(t));
            motive.iter().for_each(|m| f(&m.body));
            arms.iter().for_each(|a| f(&a.body));
        }
    }
}

/// Whether `t` mentions the global `name`.
pub(crate) fn mentions_global(t: &Term, name: &str) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, _| {
        if let Term::Global { name: g, .. } = n {
            found |= &**g == name;
        }
    });
    found
}

/// Whether `t` contains a loop.
pub(crate) fn has_loop(t: &Term) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, _| found |= matches!(n, Term::Loop { .. }));
    found
}

/// Whether `t` contains a hole.
pub(crate) fn has_hole(t: &Term) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, _| found |= matches!(n, Term::Hole { .. }));
    found
}

/// Whether the free variable with index `idx` occurs in `t`.
pub(crate) fn has_var(t: &Term, idx: u32) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, k| {
        if let Term::Var { idx: i, .. } = n {
            found |= u64::from(*i) == u64::from(idx) + u64::from(k);
        }
    });
    found
}

/// Whether a free variable occurs in `t`.
pub(crate) fn has_variables(t: &Term) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, k| found |= matches!(n, Term::Var { idx, .. } if u64::from(*idx) >= u64::from(k)));
    found
}

/// The binders of an arm for a constructor with `fields` that the kernel makes itself, below which `body` has bound `below` more
/// variables: the name of each field that `body` uses, and `_` for the others. An unused variable with the name of a field could look
/// like the constructor that a program meant to write there ([`Checker::looks_like_constructor`]).
///
/// [`Checker::looks_like_constructor`]: crate::check::Checker::looks_like_constructor
pub(crate) fn made_binders(fields: &[Param], body: &Term, below: usize) -> Vec<Name> {
    let used = |i: usize| has_var(body, u32::try_from(below + fields.len() - 1 - i).unwrap_or(u32::MAX));
    fields.iter().enumerate().map(|(i, f)| if used(i) { f.name.clone() } else { Name::from("_") }).collect()
}

/// Adds every global mentioned in `t` to `out`.
pub(crate) fn collect_globals(t: &Term, out: &mut BTreeSet<Name>) {
    walk(t, 0, &mut |n, _| {
        if let Term::Global { name, .. } = n {
            out.insert(name.clone());
        }
    });
}

/// Rebuilds `t`, replacing every free variable `Var(k + j)` (where `k` binders have been
/// crossed) by `Var(k + f(j))`.
pub(crate) fn map_free(t: &TermRef, k: u32, f: &dyn Fn(u32) -> u32) -> TermRef {
    map_vars(t, k, &|j, k, span| mk(Term::Var { idx: k.saturating_add(f(j)), span }))
}

/// Rebuilds `t`, replacing every free variable `Var(k + j)` (where `k` binders have been
/// crossed) by `f(j, k, its span)`, a term in scope of those `k` binders too.
pub(crate) fn map_vars(t: &TermRef, k: u32, f: &dyn Fn(u32, u32, Span) -> TermRef) -> TermRef {
    map_terms(t, k, &|t, k| match &**t {
        Term::Var { idx, span } if *idx >= k => Some(f(*idx - k, k, *span)),
        _ => None,
    })
}

/// Rebuilds `t` with `f(x, k)` in the place of every part `x`, below `k` binders, for which that is
/// something.
pub(crate) fn map_terms(t: &TermRef, k: u32, f: &dyn Fn(&TermRef, u32) -> Option<TermRef>) -> TermRef {
    if let Some(new) = f(t, k) {
        return new;
    }
    let go = |x: &TermRef| map_terms(x, k, f);
    let under = |x: &TermRef, n: usize| map_terms(x, bump(k, n), f);
    match &**t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => t.clone(),
        Term::Loop { vars, ret, ends, body, span } => mk(Term::Loop {
            vars: vars.iter().enumerate().map(|(i, v)| LoopVar { ty: under(&v.ty, i), init: go(&v.init), ..v.clone() }).collect(),
            ret: go(ret),
            ends: ends.map(|m| under(m, vars.len())),
            body: under(body, vars.len()),
            span: *span,
        }),
        Term::Continue { args, span } => mk(Term::Continue { args: args.iter().map(go).collect(), span: *span }),
        Term::Break { value, span } => mk(Term::Break { value: go(value), span: *span }),
        Term::Field { scrut, field, span } => mk(Term::Field { scrut: go(scrut), field: field.clone(), span: *span }),
        Term::ByType { form, args: [a, b], span } => mk(Term::ByType { form: *form, args: [go(a), go(b)], span: *span }),
        Term::Pi { mult, name, dom, cod, span } => {
            mk(Term::Pi { mult: *mult, name: name.clone(), dom: go(dom), cod: under(cod, 1), span: *span })
        }
        Term::Lam { mult, name, dom, body, span } => {
            mk(Term::Lam { mult: *mult, name: name.clone(), dom: go(dom), body: under(body, 1), span: *span })
        }
        Term::App { fun, arg, span } => mk(Term::App { fun: go(fun), arg: go(arg), span: *span }),
        Term::Let { mult, name, ty, val, body, span, run } => mk(Term::Let {
            mult: *mult,
            name: name.clone(),
            ty: ty.as_ref().map(go),
            val: go(val),
            body: under(body, 1),
            span: *span,
            run: *run,
        }),
        Term::Eq { ty, lhs, rhs, span } => mk(Term::Eq { ty: go(ty), lhs: go(lhs), rhs: go(rhs), span: *span }),
        Term::Refl { ty, val, span } => mk(Term::Refl { ty: go(ty), val: go(val), span: *span }),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => {
            mk(Term::EqElim { ty: go(ty), lhs: go(lhs), rhs: go(rhs), motive: go(motive), proof: go(proof), base: go(base), span: *span })
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => mk(Term::Match {
            scrut: go(scrut),
            scrut_ty: scrut_ty.as_ref().map(go),
            eq_name: eq_name.clone(),
            motive: motive.as_ref().map(|m| Motive { name: m.name.clone(), body: under(&m.body, 1) }),
            arms: arms.iter().map(|a| Arm { body: under(&a.body, arm_binds(a, eq_name.is_some())), ..a.clone() }).collect(),
            borrow: *borrow,
            span: *span,
        }),
    }
}

/// The number of nodes of `t` written out as a tree, or a number above `limit` when there
/// are more than that.
pub(crate) fn tree_size(t: &Term, limit: u64) -> u64 {
    let mut n = 0;
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        n += 1;
        if n > limit {
            break;
        }
        for_children(t, &mut |c| todo.push(c));
    }
    n
}

/// Moves `t` under `n` new binders.
pub(crate) fn shift(t: &TermRef, n: u32) -> TermRef {
    map_free(t, 0, &|j| j.saturating_add(n))
}

/// Moves `t` out of its `n` innermost binders. An error if it mentions one of them.
pub(crate) fn unshift(t: &TermRef, n: u32) -> Result<TermRef, ()> {
    let inside = std::cell::Cell::new(false);
    let moved = map_free(t, 0, &|j| {
        inside.set(inside.get() || j < n);
        j.saturating_sub(n)
    });
    if inside.get() {
        Err(())
    } else {
        Ok(moved)
    }
}

/// `t` lives in a context of `depth` variables. Returns `t` moved under one new innermost
/// binder that replaces the variable at de Bruijn level `lvl`.
pub(crate) fn abstract_level(t: &TermRef, depth: usize, lvl: usize) -> TermRef {
    map_free(t, 0, &|j| {
        let j_us = j as usize;
        if j_us < depth && depth - 1 - j_us == lvl {
            0
        } else {
            j.saturating_add(1)
        }
    })
}
