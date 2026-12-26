//! De Bruijn helpers on core terms used by lowering: free variables, shifting and the
//! substitution of a data type's parameters into its field types.

use std::rc::Rc;

use vow_core::{Arm, LoopVar, Motive, Span, Term, TermRef};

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

/// Splits `f(a, b)` into `f` and `[a, b]`.
pub(crate) fn spine(t: &TermRef) -> (&TermRef, Vec<&TermRef>) {
    let mut args = Vec::new();
    let mut cur = t;
    while let Term::App { fun, arg, .. } = &**cur {
        args.push(arg);
        cur = fun;
    }
    args.reverse();
    (cur, args)
}

fn arm_binds(arm: &Arm, has_eq: bool) -> u32 {
    u32::try_from(arm.binders.len()).unwrap_or(u32::MAX).saturating_add(u32::from(has_eq))
}

/// Calls `f(idx - k)` for every variable of `t` that is free at binder depth `k`.
pub(crate) fn free_vars(t: &Term, k: u32, f: &mut dyn FnMut(u32)) {
    match t {
        Term::Var { idx, .. } => {
            if *idx >= k {
                f(idx - k)
            }
        }
        Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            free_vars(dom, k, f);
            free_vars(body, k + 1, f);
        }
        Term::Loop { vars, ret, body, .. } => {
            for (i, v) in vars.iter().enumerate() {
                free_vars(&v.ty, k + i as u32, f);
                free_vars(&v.init, k, f);
            }
            free_vars(ret, k, f);
            free_vars(body, k + vars.len() as u32, f);
        }
        Term::Continue { args, .. } => {
            for a in args {
                free_vars(a, k, f);
            }
        }
        Term::Break { value, .. } => free_vars(value, k, f),
        Term::Field { scrut, .. } => free_vars(scrut, k, f),
        Term::ByType { args, .. } => args.iter().for_each(|a| free_vars(a, k, f)),
        Term::App { fun, arg, .. } => {
            free_vars(fun, k, f);
            free_vars(arg, k, f);
        }
        Term::Let { ty, val, body, .. } => {
            if let Some(ty) = ty {
                free_vars(ty, k, f);
            }
            free_vars(val, k, f);
            free_vars(body, k + 1, f);
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            free_vars(ty, k, f);
            free_vars(lhs, k, f);
            free_vars(rhs, k, f);
        }
        Term::Refl { ty, val, .. } => {
            free_vars(ty, k, f);
            free_vars(val, k, f);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            for p in [ty, lhs, rhs, motive, proof, base] {
                free_vars(p, k, f);
            }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            free_vars(scrut, k, f);
            if let Some(st) = scrut_ty {
                free_vars(st, k, f);
            }
            if let Some(m) = motive {
                free_vars(&m.body, k + 1, f);
            }
            for a in arms {
                free_vars(&a.body, k + arm_binds(a, eq_name.is_some()), f);
            }
        }
    }
}

pub(crate) fn is_closed(t: &Term) -> bool {
    let mut closed = true;
    free_vars(t, 0, &mut |_| closed = false);
    closed
}

/// Rebuilds `t`, replacing each variable free at depth `k` by `f(idx - k, k)`, which
/// must return a term valid under `k` more binders than its own context.
pub(crate) fn map_free(t: &TermRef, k: u32, f: &mut dyn FnMut(u32, u32) -> TermRef) -> TermRef {
    map_terms(t, k, &mut |t, k| match &**t {
        Term::Var { idx, .. } if *idx >= k => Some(f(idx - k, k)),
        _ => None,
    })
}

/// Rebuilds `t` with `f(x, k)` in the place of every part `x`, below `k` binders, for which that is something.
pub(crate) fn map_terms(t: &TermRef, k: u32, f: &mut dyn FnMut(&TermRef, u32) -> Option<TermRef>) -> TermRef {
    if let Some(new) = f(t, k) {
        return new;
    }
    let go = |t: &TermRef, k: u32, f: &mut dyn FnMut(&TermRef, u32) -> Option<TermRef>| map_terms(t, k, f);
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
        Term::Loop { vars, ret, ends, body, span } => {
            let n = vars.len() as u32;
            let vars = vars
                .iter()
                .enumerate()
                .map(|(i, v)| LoopVar { ty: go(&v.ty, k + i as u32, f), init: go(&v.init, k, f), ..v.clone() })
                .collect();
            mk(Term::Loop { vars, ret: go(ret, k, f), ends: ends.map(|m| go(m, k + n, f)), body: go(body, k + n, f), span: *span })
        }
        Term::Continue { args, span } => mk(Term::Continue { args: args.iter().map(|a| go(a, k, f)).collect(), span: *span }),
        Term::Break { value, span } => mk(Term::Break { value: go(value, k, f), span: *span }),
        Term::Field { scrut, field, span } => mk(Term::Field { scrut: go(scrut, k, f), field: field.clone(), span: *span }),
        Term::ByType { form, args: [a, b], span } => mk(Term::ByType { form: *form, args: [go(a, k, f), go(b, k, f)], span: *span }),
        Term::Pi { mult, name, dom, cod, span } => {
            mk(Term::Pi { mult: *mult, name: name.clone(), dom: go(dom, k, f), cod: go(cod, k + 1, f), span: *span })
        }
        Term::Lam { mult, name, dom, body, span } => {
            mk(Term::Lam { mult: *mult, name: name.clone(), dom: go(dom, k, f), body: go(body, k + 1, f), span: *span })
        }
        Term::App { fun, arg, span } => mk(Term::App { fun: go(fun, k, f), arg: go(arg, k, f), span: *span }),
        Term::Let { mult, name, ty, val, body, span, run } => mk(Term::Let {
            mult: *mult,
            name: name.clone(),
            ty: ty.as_ref().map(|ty| go(ty, k, f)),
            val: go(val, k, f),
            body: go(body, k + 1, f),
            span: *span,
            run: *run,
        }),
        Term::Eq { ty, lhs, rhs, span } => mk(Term::Eq { ty: go(ty, k, f), lhs: go(lhs, k, f), rhs: go(rhs, k, f), span: *span }),
        Term::Refl { ty, val, span } => mk(Term::Refl { ty: go(ty, k, f), val: go(val, k, f), span: *span }),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => mk(Term::EqElim {
            ty: go(ty, k, f),
            lhs: go(lhs, k, f),
            rhs: go(rhs, k, f),
            motive: go(motive, k, f),
            proof: go(proof, k, f),
            base: go(base, k, f),
            span: *span,
        }),
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => mk(Term::Match {
            scrut: go(scrut, k, f),
            scrut_ty: scrut_ty.as_ref().map(|st| go(st, k, f)),
            eq_name: eq_name.clone(),
            motive: motive.as_ref().map(|m| Motive { name: m.name.clone(), body: go(&m.body, k + 1, f) }),
            arms: arms.iter().map(|a| Arm { body: go(&a.body, k + arm_binds(a, eq_name.is_some()), f), ..a.clone() }).collect(),
            borrow: *borrow,
            span: *span,
        }),
    }
}

/// Adds `by` to every free variable of `t`.
pub(crate) fn shift(t: &TermRef, by: u32) -> TermRef {
    if by == 0 {
        return t.clone();
    }
    map_free(t, 0, &mut |i, k| var(i.saturating_add(by).saturating_add(k)))
}

/// A constructor field's type, declared in scope of the data type's parameters and the
/// earlier fields (`fields_before` of them, innermost), rewritten into a context that
/// ends with those same fields: the parameters are replaced by `args`, which are valid
/// in the context just before the fields.
pub(crate) fn subst_params(ty: &TermRef, args: &[TermRef], fields_before: u32) -> TermRef {
    let np = args.len();
    map_free(ty, 0, &mut |r, k| {
        if r < fields_before {
            var(r + k)
        } else {
            let p = (r - fields_before) as usize;
            match np.checked_sub(p + 1) {
                Some(i) => shift(&args[i], fields_before + k),
                // Out of the declaration's scope: cannot happen for checked declarations.
                None => var(r - np as u32 + k),
            }
        }
    })
}

/// A canonical encoding of a term's structure: de Bruijn indices, global names, literals,
/// levels and multiplicities, with no binder names and no spans. Two terms have the same
/// key exactly when they are syntactically equal up to binder names, so keys of normal
/// forms identify definitionally equal terms. Global names consist of identifier
/// characters and dots, so they cannot be confused with the delimiters.
pub(crate) fn key(t: &Term) -> String {
    let mut out = String::new();
    key_into(t, &mut out);
    out
}

fn key_into(t: &Term, out: &mut String) {
    use std::fmt::Write;
    let m = |m: &vow_core::Mult| match m {
        vow_core::Mult::Ghost => 'g',
        vow_core::Mult::Many => 'm',
        vow_core::Mult::Linear => 'l',
        vow_core::Mult::Ref => 'r',
    };
    match t {
        Term::Var { idx, .. } => {
            let _ = write!(out, "v{idx} ");
        }
        Term::Global { name, .. } => {
            let _ = write!(out, "G{name} ");
        }
        Term::Type { level, .. } => {
            let _ = write!(out, "T{level} ");
        }
        Term::Int { value, .. } => {
            let _ = write!(out, "i{value} ");
        }
        Term::Hole { .. } => out.push_str("? "),
        Term::LeftOut { .. } => out.push_str("_ "),
        Term::ByType { form, args, .. } => {
            out.push_str(&format!("{form:?} "));
            args.iter().for_each(|a| key_into(a, out));
        }
        Term::Own { .. } => out.push_str("O "),
        Term::Auto { .. } => out.push_str("U "),
        Term::Float { bits, .. } => {
            let _ = write!(out, "f{:x} ", vow_core::canonical_f64(*bits));
        }
        Term::Str { bytes, .. } => {
            out.push('s');
            for b in bytes.iter() {
                let _ = write!(out, "{b:02x}");
            }
            out.push(' ');
        }
        Term::Loop { vars, ret, body, .. } => {
            out.push_str("(W ");
            for v in vars {
                out.push(m(&v.mult));
                out.push(' ');
                key_into(&v.ty, out);
                key_into(&v.init, out);
            }
            out.push_str("; ");
            key_into(ret, out);
            key_into(body, out);
            out.push(')');
        }
        Term::Continue { args, .. } => {
            out.push_str("(C ");
            for a in args {
                key_into(a, out);
            }
            out.push(')');
        }
        Term::Break { value, .. } => {
            out.push_str("(B ");
            key_into(value, out);
            out.push(')');
        }
        Term::Field { scrut, field, .. } => {
            let _ = write!(out, "(F {field} ");
            key_into(scrut, out);
            out.push(')');
        }
        Term::Pi { mult, dom, cod, .. } => {
            out.push_str("(P");
            out.push(m(mult));
            out.push(' ');
            key_into(dom, out);
            key_into(cod, out);
            out.push(')');
        }
        Term::Lam { mult, dom, body, .. } => {
            out.push_str("(L");
            out.push(m(mult));
            out.push(' ');
            key_into(dom, out);
            key_into(body, out);
            out.push(')');
        }
        Term::App { fun, arg, .. } => {
            out.push_str("(A ");
            key_into(fun, out);
            key_into(arg, out);
            out.push(')');
        }
        Term::Let { mult, ty, val, body, .. } => {
            out.push_str("(D");
            out.push(m(mult));
            out.push(' ');
            match ty {
                Some(ty) => key_into(ty, out),
                None => out.push_str("_ "),
            }
            key_into(val, out);
            key_into(body, out);
            out.push(')');
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            out.push_str("(E ");
            for p in [ty, lhs, rhs] {
                key_into(p, out);
            }
            out.push(')');
        }
        Term::Refl { ty, val, .. } => {
            out.push_str("(R ");
            key_into(ty, out);
            key_into(val, out);
            out.push(')');
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            out.push_str("(J ");
            for p in [ty, lhs, rhs, motive, proof, base] {
                key_into(p, out);
            }
            out.push(')');
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            out.push_str(if eq_name.is_some() { "(Mh " } else { "(M " });
            key_into(scrut, out);
            match scrut_ty {
                Some(st) => key_into(st, out),
                None => out.push_str("_ "),
            }
            match motive {
                Some(mo) => key_into(&mo.body, out),
                None => out.push_str("_ "),
            }
            for a in arms {
                let _ = write!(out, "[{} {} ", a.ctor, a.binders.len());
                key_into(&a.body, out);
                out.push(']');
            }
            out.push(')');
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::Mult;

    fn lam(name: &str, body: TermRef) -> TermRef {
        mk(Term::Lam { mult: Mult::Many, name: name.into(), dom: global("Type"), body, span: Span::NONE })
    }

    #[test]
    fn keys_ignore_binder_names_but_not_structure() {
        // `fn(P2: Type) => P2` (a variable) and `fn(x: Type) => P2` (a global) print
        // alike when the binder is named like the global; their keys must differ.
        let bound = lam("P2", var(0));
        let global_body = lam("P2", global("P2"));
        assert_ne!(key(&bound), key(&global_body));
        assert_eq!(key(&bound), key(&lam("y", var(0))));
    }
}
